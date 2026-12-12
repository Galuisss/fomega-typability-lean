import FomegaCollapse.TargetBridge
import FomegaCollapse.RankRules

/-! Reading an arbitrary first-order template as a constructor. Its slots
are bound in application order, so saturation beta-reduces to plugging. -/
namespace FomegaCollapse.Target

variable {V W : World} {K L : List Kind} {n : Nat}

theorem sat_fits {f : Con K (arity n)} {a : Fin n → Con K .star}
    (hf : f.Fits 1) (ha : ∀ i, (a i).Fits 1) : (sat f a).Fits 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih ⟨hf, ha 0⟩ (fun i => ha i.succ)

theorem read_fits (p : Names V K) (A : Ty V) : (read p A).Fits 1 := by
  induction A generalizing K with
  | @app V n x a ih => exact sat_fits (arity_le n) (fun i => ih i p)
  | arr _ _ ih jh => exact ⟨ih p, jh p⟩
  | all k _ ih => exact ⟨arity_le k, ih (p.up k)⟩

namespace Template

def ext (K : List Kind) : Nat → List Kind
  | 0 => K
  | n+1 => ext (.star :: K) n

def wk : {K : List Kind} → (n : Nat) → KRen K (ext K n)
  | _, 0, _, x => x
  | K, n+1, _, x => wk (K := .star :: K) n (.old x)

def hole : {K : List Kind} → {n : Nat} → Fin n → KVar (ext K n) .star
  | _, 0, i => Fin.elim0 i
  | K, n+1, i => Fin.cases (wk (K := .star :: K) n .top) (fun j => hole (K := .star :: K) j) i

def names (p : Names V K) (n : Nat) : Names (Slots V n) (ext K n)
  | _, .old x => wk n (p x)
  | _, .hole i => hole i

def curry : {K : List Kind} → {n : Nat} → Con (ext K n) .star → Con K (arity n)
  | _, 0, t => t
  | K, n+1, t => .lam (curry (K := .star :: K) (n := n) t)

theorem curry_fits {t : Con (ext K n) .star} (h : t.Fits 1) :
    (curry (K := K) (n := n) t).Fits 1 := by
  induction n generalizing K with
  | zero => exact h
  | succ n ih => exact ⟨arity_le (n+1), ih (K := .star :: K) h⟩

def push (s : KSub K L) (a : Con L .star) : KSub (.star :: K) L
  | _, .top => a
  | _, .old x => s x

def fill : {K : List Kind} → {n : Nat} → KSub K L → (Fin n → Con L .star) → KSub (ext K n) L
  | _, 0, s, _ => s
  | _, n+1, s, a => fill (n := n) (push s (a 0)) (fun i => a i.succ)

theorem fill_old (s : KSub K L) (a : Fin n → Con L .star) {j} (x : KVar K j) :
    fill s a (wk n x) = s x := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih => exact ih (push s (a 0)) (fun i => a i.succ) (.old x)

theorem fill_hole (s : KSub K L) (a : Fin n → Con L .star) (i : Fin n) :
    fill s a (hole i) = a i := by
  induction n generalizing K with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact fill_old (push s (a 0)) (fun i : Fin n => a i.succ) .top
    | succ i =>
      exact ih (push s (a 0)) (fun i => a i.succ) i

theorem sub_push (s : KSub K L) (a : Con L .star) {i : Kind} (t : Con (.star :: K) i) :
    (t.sub (s.lift .star)).openAt a = t.sub (push s a) := by
  rw [Con.openAt, Con.sub_sub]
  congr 1
  funext j x
  cases x with
  | top => rfl
  | old x => exact Con.open_wk (s x) a

theorem sat_curry (s : KSub K L) (a : Fin n → Con L .star) (t : Con (ext K n) .star) :
    Con.Conv (sat ((curry (K := K) (n := n) t).sub s) a) (t.sub (fill s a)) := by
  induction n generalizing K with
  | zero => exact .refl _
  | succ n ih =>
    change Con.Conv (sat (n := n) (.ap (.lam ((curry (K := .star :: K) (n := n) t).sub (s.lift .star))) (a 0)) (fun i => a i.succ)) _
    refine .trans (sat_conv _ _ _ _ (.beta _ _) (fun _ => .refl _)) ?_
    rw [sub_push]
    exact ih (push s (a 0)) (fun i => a i.succ) t

def lift : {K L : List Kind} → (n : Nat) → KRen K L → KRen (ext K n) (ext L n)
  | _, _, 0, r => r
  | _, _, n+1, r => lift n (r.lift .star)

theorem lift_wk (r : KRen K L) (n : Nat) {j} (x : KVar K j) :
    lift n r (wk n x) = wk n (r x) := by
  induction n generalizing K L with
  | zero => rfl
  | succ n ih => exact ih (r.lift .star) (.old x)

theorem lift_hole (r : KRen K L) (i : Fin n) :
    lift n r (hole i) = hole i := by
  induction n generalizing K L with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact lift_wk (r.lift .star) n .top
    | succ i => exact ih (r.lift .star) i

theorem curry_ren (r : KRen K L) (t : Con (ext K n) .star) :
    (curry (n := n) t).ren r = curry (K := L) (n := n) (t.ren (lift n r)) := by
  induction n generalizing K L with
  | zero => rfl
  | succ n ih =>
    exact congrArg Con.lam (ih (r.lift .star) t)

def atAtom (q : Names W L) : {i : Nat} → Atom W i → Con L (arity i)
  | _, .var y => .var (q y)
  | _, .val A => read q A

theorem atAtom_ren (q : Names W L) (k : Nat) (x : Atom W n) :
    (atAtom q x).ren KRen.wk = atAtom (q.up k) (x.ren Ren.wk) := by
  cases x with
  | var y => rfl
  | val A => exact read_ren q (q.up k) Ren.wk KRen.wk (by intros; rfl) A

theorem read_ground (p : Names V K) (q : Names W L) (g : Ground V W) (s : KSub K L)
    (e : ∀ ⦃i⦄ (x : V i), s (p x) = atAtom q (g x)) (A : Ty V) :
    (read p A).sub s = read q (A.ground g) := by
  induction A generalizing W K L with
  | app x a ih =>
    rw [read, Ty.ground, sat_sub, Con.sub, e]
    generalize g x = v
    cases v with
    | var y =>
      simp only [Atom.run, read, atAtom, fun i => ih i p q g s e]
    | val B => rfl
  | arr _ _ ih jh => simp only [read, Con.sub, Ty.ground, ih p q g s e, jh p q g s e]
  | all k _ ih =>
    rw [read, Con.sub, Ty.ground, read]
    congr 1
    apply ih
    intro i x
    cases x with
    | top => rfl
    | old y =>
      simp only [Names.up, KSub.lift, Ground.lift, e, atAtom_ren]

end Template

def readTpl (p : Names V K) (t : Tpl V n) : Con K (arity n) :=
  Template.curry (n := n) (read (Template.names p n) t)

theorem readTpl_fits (p : Names V K) (t : Tpl V n) : (readTpl p t).Fits 1 :=
  Template.curry_fits (n := n) (K := K) (read_fits _ t)

theorem readTpl_ren (p : Names V K) (q : Names W L) (r : Ren V W) (s : KRen K L)
    (e : ∀ ⦃i⦄ (x : V i), s (p x) = q (r x)) (t : Tpl V n) :
    (readTpl p t).ren s = readTpl q (t.ren (Ren.slots r n)) := by
  rw [readTpl, readTpl, Template.curry_ren]
  congr 1
  apply read_ren
  intro i x
  cases x with
  | old y => simp only [Template.names, Template.lift_wk, e, Ren.slots]
  | hole i => exact Template.lift_hole s i

theorem readTpl_sat (p : Names V K) (t : Tpl V n) (a : Fin n → Ty V) :
    Con.Conv (sat (readTpl p t) (fun i => read p (a i))) (read p (Tpl.run t a)) := by
  have h := Template.sat_curry (K := K) KSub.identity (fun i => read p (a i))
    (read (Template.names p n) t)
  rw [Con.sub_id] at h
  have e := Template.read_ground (Template.names p n) p (Ground.plug a)
    (Template.fill KSub.identity (fun i => read p (a i))) (by
      intro i x
      cases x with
      | old y => exact Template.fill_old KSub.identity _ (p y)
      | hole i => exact Template.fill_hole KSub.identity (fun i => read p (a i)) i) t
  rw [e] at h
  exact h

end FomegaCollapse.Target
