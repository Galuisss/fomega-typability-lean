import FomegaCollapse.FirstOrder

/-! Unary templates built from first-order selectors. All the constructions
commute with arbitrary simultaneous substitution. -/

namespace FomegaCollapse.Upper
variable {V W Z U : World} {k n i : Nat}

def ren (r : Ren V W) (p : Tpl V k) : Tpl W k := p.ren (Ren.slots r k)
def sub (s : Sub V W) (p : Tpl V k) : Tpl W k := p.sub (Sub.slots s k)
def asSub (r : Ren V W) : Sub V W := fun ⦃_⦄ x => Tpl.atom (r x)

theorem ren_as_sub (r : Ren V W) (A : Ty V) : A.ren r = A.sub (asSub r) := by
  have e := Ty.ren_sub Sub.identity (asSub r) (fun ⦃_⦄ x => x) r
    (by intro i x; exact Tpl.atom_ren _ _) A
  simpa only [Ty.sub_id, Ty.ren_id] using e

@[simp] theorem sub_ren (r : Ren V W) (p : Tpl V k) : sub (asSub r) p = ren r p := by
  unfold sub ren
  rw [ren_as_sub]
  congr 1
  funext i x
  cases x with
  | old => exact Tpl.atom_ren _ _
  | hole => rfl

@[simp] theorem sub_atom (s : Sub V W) (x : V n) :
    sub s (Tpl.atom x) = s x := Tpl.atom_sub ..

private theorem square_sub (s : Sub V W) (t : Sub Z U) (r : Ren V Z) (q : Ren W U)
    (e : ∀ ⦃n⦄ (x : V n), ren q (s x) = t (r x)) (p : Tpl V k) :
    sub t (ren r p) = ren q (sub s p) := by
  symm
  apply Ty.ren_sub
  intro i x
  cases x with
  | old x =>
    simp only [Sub.slots, Ren.slots, ← e, ren, Ty.ren_ren]
    congr 1
    funext j y
    cases y <;> rfl
  | hole j => exact Tpl.atom_ren _ _

theorem sub_wk (s : Sub V W) (p : Tpl V k) :
    sub (Sub.lift s i) (ren Ren.wk p) = ren Ren.wk (sub s p) :=
  square_sub s _ _ _ (by intros; rfl) p

theorem sub_base (s : Sub V W) (p : Tpl V k) :
    sub (Sub.slots s i) (ren Ren.base p) = ren Ren.base (sub s p) :=
  square_sub s _ _ _ (by intros; rfl) p

@[simp] theorem open_wk (p : Tpl V k) (t : Tpl V n) :
    sub (Sub.openAt t) (ren Ren.wk p) = p := by
  have e := square_sub (asSub (V := V) (fun ⦃_⦄ x => x)) (Sub.openAt t)
    Ren.wk (fun ⦃_⦄ x => x) (by intro _ x; exact Tpl.atom_ren _ _) p
  have hr (q : Tpl V k) : ren (fun ⦃_⦄ x => x) q = q := by
    unfold ren
    have h : Ren.slots (V := V) (fun ⦃_⦄ x => x) k = (fun ⦃_⦄ x => x) := by
      funext i x
      cases x <;> rfl
    rw [h, Ty.ren_id]
  simpa only [sub_ren, hr] using e

def proj (i : Fin n) : Tpl V n := .app (.hole i) Fin.elim0

@[simp] theorem ren_proj (r : Ren V W) (i : Fin n) :
    ren r (proj i) = proj i := by
  simp only [ren, proj, Ty.ren, Ren.slots]
  congr 1
  funext j
  exact Fin.elim0 j

@[simp] theorem sub_proj (s : Sub V W) (i : Fin n) :
    sub s (proj i) = proj i := by
  simp only [sub, proj, Ty.sub, Sub.slots, Tpl.atom_run]
  congr 1
  funext j
  exact Fin.elim0 j

/-- Pointwise choice between unary templates. -/
def choose (g : Tpl V k) (f : Fin k → Tpl V 1) : Tpl V 1 :=
  Tpl.run (ren Ren.base g) f

@[simp] theorem choose_proj (i : Fin k) (f : Fin k → Tpl V 1) :
    choose (proj i) f = f i := by rw [choose, ren_proj]; rfl

@[simp] theorem sub_choose (s : Sub V W) (g : Tpl V k) (f : Fin k → Tpl V 1) :
    sub s (choose g f) = choose (sub s g) (fun i => sub s (f i)) := by
  unfold choose
  unfold sub
  rw [Tpl.sub_run]
  rw [show (ren Ren.base g).sub (Sub.slots (Sub.slots s 1) k) =
    ren Ren.base (g.sub (Sub.slots s k)) from sub_base _ _]

def call (p : Tpl V 1) (t : Ty V) : Ty V := Tpl.run p (fun _ => t)

def sq (p : Tpl V 1) : Tpl V 1 := choose p (fun _ => p)

@[simp] theorem call_sq (p : Tpl V 1) (t : Ty V) : call (sq p) t = call p (call p t) := by
  unfold sq choose call ren Tpl.run
  rw [Ty.ground_ground, Ty.ground_after_ren]
  congr 1
  funext j x
  cases x <;> rfl

@[simp] theorem sub_sq (s : Sub V W) (p : Tpl V 1) :
    sub s (sq p) = sq (sub s p) := by simp only [sq, sub_choose]

def alt (r : Tpl V 2) (a b : Tpl V 1) : Tpl V 1 :=
  choose r fun i => if i = 0 then a else b

@[simp] theorem alt_zero (a b : Tpl V 1) : alt (proj 0) a b = a := by simp [alt]
@[simp] theorem alt_one (a b : Tpl V 1) : alt (proj 1) a b = b := by simp [alt]

@[simp] theorem sub_alt (s : Sub V W) (r : Tpl V 2) (a b : Tpl V 1) :
    sub s (alt r a b) = alt (sub s r) (sub s a) (sub s b) := by
  simp only [alt, sub_choose]
  congr 1
  funext j
  split <;> rfl

abbrev Row (V : World) := Nat → Tpl V 2

def shift (r : Row V) : Row V := fun i => r (i+1)
def add (t : Tpl V 2) (r : Row V) : Row V
  | 0 => t
  | i+1 => r i

def nilRow : Row V := fun _ => proj 0

def renRow (s : Ren V W) (r : Row V) : Row W := fun i => ren s (r i)
def subRow (s : Sub V W) (r : Row V) : Row W := fun i => sub s (r i)

@[simp] theorem subRow_ren (s : Ren V W) (r : Row V) :
    subRow (asSub s) r = renRow s r := by funext; simp [subRow, renRow]

@[simp] theorem renRow_nil (s : Ren V W) : renRow s nilRow = nilRow := by
  funext i
  simp [renRow, nilRow]

@[simp] theorem subRow_nil (s : Sub V W) : subRow s nilRow = nilRow := by
  funext i
  simp [subRow, nilRow]

theorem subRow_wk (s : Sub V W) (r : Row V) :
    subRow (Sub.lift s i) (renRow Ren.wk r) = renRow Ren.wk (subRow s r) := by
  funext j
  exact sub_wk _ _

@[simp] theorem openRow_wk (t : Tpl V k) (r : Row V) :
    subRow (Sub.openAt t) (renRow Ren.wk r) = r := by
  funext j
  exact open_wk _ _

@[simp] theorem subRow_add (s : Sub V W) (t : Tpl V 2) (r : Row V) :
    subRow s (add t r) = add (sub s t) (subRow s r) := by
  funext j
  cases j <;> rfl

/-- A generic unary constructor transformer with at most i active choices. -/
def level (r : Row V) : Nat → Tpl V 1 → Tpl V 1
  | 0, p => sq p
  | i+1, p => alt (r 0) (sq p) (level (shift r) i (level (shift r) i p))

def lower (g : Tpl V n) (r : Row V) (p : Tpl V 1) : Tpl V 1 :=
  choose g fun i => level r i.val p

def upper (g : Tpl V n) (r : Row V) (p : Tpl V 1) : Tpl V 1 :=
  alt (r 0) (sq p) (lower g (shift r) (lower g (shift r) p))

@[simp] theorem sub_level (s : Sub V W) (r : Row V) (i : Nat) (p : Tpl V 1) :
    sub s (level r i p) = level (subRow s r) i (sub s p) := by
  induction i generalizing r p with
  | zero => simp only [level, sub_sq]
  | succ i ih =>
    simp only [level, sub_alt, sub_sq, ih]
    rfl

@[simp] theorem sub_lower (s : Sub V W) (g : Tpl V n) (r : Row V) (p : Tpl V 1) :
    sub s (lower g r p) = lower (sub s g) (subRow s r) (sub s p) := by
  simp only [lower, sub_choose, sub_level]

@[simp] theorem sub_upper (s : Sub V W) (g : Tpl V n) (r : Row V) (p : Tpl V 1) :
    sub s (upper g r p) = upper (sub s g) (subRow s r) (sub s p) := by
  simp only [upper, sub_alt, sub_sq, sub_lower]
  rfl

@[simp] theorem lower_proj (r : Row V) (p : Tpl V 1) (i : Fin n) :
    lower (proj i) r p = level r i.val p := by simp [lower]

@[simp] theorem upper_proj (r : Row V) (p : Tpl V 1) (i : Fin n) :
    upper (proj i) r p = level r (i.val+1) p := by simp only [upper, lower_proj, level]

theorem level_congr {r r' : Row V} (e : ∀ j, j < i → r j = r' j) (p : Tpl V 1) :
    level r i p = level r' i p := by
  induction i generalizing r r' p with
  | zero => rfl
  | succ i ih =>
    have e' (j : Nat) (h : j < i) : shift r j = shift r' j := e _ (by omega)
    rw [level, level, e 0 (by omega), ih e', ih e']

theorem lower_congr {r r' : Row V} (e : ∀ j, j+1 < n → r j = r' j) (g : Tpl V n)
    (p : Tpl V 1) : lower g r p = lower g r' p := by
  unfold lower
  congr 1
  funext j
  exact level_congr (fun l hl => e l (by omega)) p

end FomegaCollapse.Upper
