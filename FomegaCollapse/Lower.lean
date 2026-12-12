import FomegaCollapse.LowerExtract
import FomegaCollapse.ChainHeight

namespace FomegaCollapse
open Tm
variable {V : World} {Γ : Ctx V} {H n : Nat} {A : Ty V}

/-- Even though both children of this redex are normal, every F₁ proof
has a doubly exponential lower bound on its maximum judgment height. -/
theorem BHas.witness_lower (h : BHas H Γ (.ap (num (n+2)) (witness 1)) A) :
    2^(2^n) + 2 ≤ H^(5*(n+2)) := by
  obtain ⟨_,_,hc,ht⟩ := h.chain_witness
  exact Nat.le_trans (Has.chain_tail_height (r := 1) (n := n) ht) hc

theorem BHas.witness_height (h : BHas H Γ (.ap (num n) (witness 1)) A)
    (hn : 2 ≤ n) : 2^(2^(n-2)) + 2 ≤ H^(5*n) := by
  obtain ⟨m,e⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  subst n
  exact h.witness_lower

private theorem twenty_linear (hn : 18 ≤ n) : 20*n ≤ 2^(n/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 20
    · have e : n = 18 ∨ n = 19 := by omega
      rcases e with rfl | rfl <;> decide
    have hi := ih (n-2) (by omega) (by omega)
    rw [show n/2 = (n-2)/2 + 1 by omega, Nat.pow_succ]
    omega

private theorem half_exponent (hn : 18 ≤ n) : 2^(n/2) * (5*n) ≤ 2^(n-2) := by
  have h := Nat.mul_le_mul_left (2^(n/2)) (twenty_linear hn)
  rw [← Nat.pow_add] at h
  have h' := Nat.le_trans h
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show n/2+n/2 ≤ n by omega))
  have e : 2^n = 2^(n-2)*4 := by
    calc
      _ = 2^(n-2+2) := congrArg (fun k => 2^k) (by omega)
      _ = _ := Nat.pow_add 2 (n-2) 2
  rw [e, show 20*n = 5*n*4 by omega, ← Nat.mul_assoc] at h'
  omega

/-- An explicit asymptotic consequence independent of the term context. -/
theorem BHas.witness_doubly_exponential
    (h : BHas H Γ (.ap (num n) (witness 1)) A) (hn : 18 ≤ n) :
    2^(2^(n/2)) ≤ H := by
  have h₀ := h.witness_height (by omega)
  apply Nat.le_of_not_gt
  intro he
  have h₁ := Nat.pow_lt_pow_left he (n := 5*n) (by omega)
  rw [← Nat.pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (half_exponent hn)
  omega

end FomegaCollapse
