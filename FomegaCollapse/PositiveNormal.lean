import FomegaCollapse.Witness

namespace FomegaCollapse.Tm

def Normal : Tm → Prop
  | .var _ => True
  | .lam t => Normal t
  | .ap f x => Normal f ∧ Normal x ∧ ∀ b, f ≠ .lam b

theorem tail_below {n : Nat} {f : Tm} (h : Below n f) (r : Nat) : Below n (tail r f) := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    apply ih
    refine ⟨h,?_⟩
    cases r <;> simp [seed, D, K, Below]

theorem tail_normal {f : Tm} (h : Normal f) (hn : ∀ b, f ≠ .lam b) (r : Nat) :
    Normal (tail r f) := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    apply ih (f := .ap f (seed r)) _ (by simp)
    refine ⟨h,?_,hn⟩
    cases r <;> simp [seed, D, K, Normal]

theorem witness_closed (r : Nat) : Below 0 (witness r) := by
  have h := tail_below (n:=3) (f:=.var 1) (by simp [Below]) r
  have e : Below 3 (seed r) := by cases r <;> simp [seed, D, K, Below]
  simp [witness, Below, square, ren, e, h]

theorem witness_normal (r : Nat) : Normal (witness r) := by
  have h := tail_normal (f:=.var 1) trivial (by simp) r
  have e : Normal (seed r) := by cases r <;> simp [seed,D,K,Normal]
  simp [witness, Normal, square, ren, e, h]
end FomegaCollapse.Tm
