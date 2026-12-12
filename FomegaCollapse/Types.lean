import Std

namespace FomegaCollapse
/-- Constructor variable names indexed by their arity. -/
abbrev World := Nat → Type

/-- A fresh constructor of arity k. -/
inductive Next (V : World) (k : Nat) : World where
  | old {n} (x : V n) : Next V k n
  | top : Next V k k

/-- Free ground holes for an n-ary first-order constructor. -/
inductive Slots (V : World) (n : Nat) : World where
  | old {m} (x : V m) : Slots V n m
  | hole (i : Fin n) : Slots V n 0

/-- Normal first-order types use saturated constructor applications. -/
inductive Ty : World → Type 1 where
  | app {V n} (x : V n) (args : Fin n → Ty V) : Ty V
  | arr {V} (A B : Ty V) : Ty V
  | all {V} (k : Nat) (A : Ty (Next V k)) : Ty V

abbrev Tpl (V : World) (n : Nat) := Ty (Slots V n)

abbrev Ren (V W : World) := ∀ ⦃n⦄, V n → W n
abbrev Sub (V W : World) := ∀ ⦃n⦄, V n → Tpl W n

variable {V W Z U : World} {n m k : Nat}

def Ren.wk : Ren V (Next V k) := fun ⦃_⦄ x => .old x

def Ren.lift (r : Ren V W) (k : Nat) : Ren (Next V k) (Next W k)
  | _, .old x => .old (r x)
  | _, .top => .top

def Ren.slots (r : Ren V W) (n : Nat) : Ren (Slots V n) (Slots W n)
  | _, .old x => .old (r x)
  | _, .hole i => .hole i

def Ty.ren : {V W : World} → Ren V W → Ty V → Ty W
  | _, _, r, .app x a => .app (r x) (fun i => Ty.ren r (a i))
  | _, _, r, .arr A B => .arr (Ty.ren r A) (Ty.ren r B)
  | _, _, r, .all k A => .all k (Ty.ren (Ren.lift r k) A)

theorem Ty.ren_ren (r : Ren V W) (s : Ren W Z) (A : Ty V) :
    (A.ren r).ren s = A.ren (fun ⦃_⦄ x => s (r x)) := by
  induction A generalizing W Z with
  | app x a ih =>
    simp only [ren, ih]
  | arr A B ih jh => simp only [ren, ih, jh]
  | all k A ih =>
    simp only [ren, ih]
    congr 2
    funext i x
    cases x <;> rfl

theorem Ty.ren_id (A : Ty V) : A.ren (fun ⦃_⦄ x => x) = A := by
  induction A with
  | app x a ih => simp only [ren, ih]
  | arr A B ih jh => simp only [ren, ih, jh]
  | @all V k A ih =>
    have e : Ren.lift (V := V) (fun ⦃_⦄ x => x) k = (fun ⦃_⦄ x => x) := by
      funext i x
      cases x <;> rfl
    simp only [ren, e, ih]

def Tpl.atom (x : V n) : Tpl V n :=
  .app (.old x) (fun i => .app (.hole i) Fin.elim0)

def Sub.lift (s : Sub V W) (k : Nat) : Sub (Next V k) (Next W k)
  | n, .old x => (s x).ren (Ren.slots Ren.wk n)
  | _, .top => Tpl.atom Next.top

inductive Atom (W : World) : Nat → Type 1 where
  | var {n : Nat} (x : W n) : Atom W n
  | val (a : Ty W) : Atom W 0

def Atom.run : Atom W n → (Fin n → Ty W) → Ty W
  | .var x, a => .app x a
  | .val a, _ => a

abbrev Ground (V W : World) := ∀ ⦃n⦄, V n → Atom W n

def Atom.ren (r : Ren W Z) : Atom W n → Atom Z n
  | .var x => .var (r x)
  | .val A => .val (A.ren r)

def Ground.lift (g : Ground V W) (k : Nat) : Ground (Next V k) (Next W k)
  | _, .old x => (g x).ren Ren.wk
  | _, .top => .var .top

def Ty.ground : {V W : World} → Ground V W → Ty V → Ty W
  | _, _, g, .app x a => (g x).run (fun i => Ty.ground g (a i))
  | _, _, g, .arr A B => .arr (Ty.ground g A) (Ty.ground g B)
  | _, _, g, .all k A => .all k (Ty.ground (Ground.lift g k) A)

def Ground.plug (a : Fin n → Ty W) : Ground (Slots W n) W
  | _, .old x => .var x
  | _, .hole i => .val (a i)

def Tpl.run (t : Tpl W n) (a : Fin n → Ty W) : Ty W :=
  t.ground (Ground.plug a)

/-- Simultaneous capture-avoiding substitution, evaluated by plugging each
argument into the corresponding nullary slot of a template. -/
def Ty.sub : {V W : World} → Sub V W → Ty V → Ty W
  | _, _, s, .app x a => Tpl.run (s x) (fun i => Ty.sub s (a i))
  | _, _, s, .arr A B => .arr (Ty.sub s A) (Ty.sub s B)
  | _, _, s, .all k A => .all k (Ty.sub (Sub.lift s k) A)

@[simp] theorem Tpl.atom_run (x : V n) (a : Fin n → Ty V) :
    Tpl.run (Tpl.atom x) a = Ty.app x a := rfl

def Sub.openAt (t : Tpl V k) : Sub (Next V k) V
  | _, .old x => Tpl.atom x
  | _, .top => t

end FomegaCollapse
