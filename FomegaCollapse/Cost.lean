import FomegaCollapse.Iteration
import FomegaCollapse.FirstNorm
import FomegaCollapse.Lower
import FomegaCollapse.Upper

/-! Both sides of the comparison refer to the same calculus and the
same height of normal constructors. -/
namespace FomegaCollapse
open Target

variable {H n : Nat} {m : Tm}

theorem height_one_iff :
    HeightAt 1 m H ↔ ∃ (K : List Kind) (A : Ty (FirstWorld K)), BHas H [] m A := by
  constructor
  · rintro ⟨K,_,ht⟩
    obtain ⟨T,hT,_⟩ := ht.toBHas (firstNames K) (first_full K) (first_faithful K)
      (ReadCtx.nil _)
    exact ⟨K,T,hT⟩
  · rintro ⟨K,T,hT⟩
    exact ⟨K,_,hT.measured (firstNames K)⟩

theorem height_lower (h : HeightAt 1 (exampleAt n) H) (hn : 2 ≤ n) :
    2^(2^(n-2)) + 2 ≤ H^(5*n) := by
  obtain ⟨_,_,ht⟩ := height_one_iff.mp h
  exact ht.witness_height hn

theorem height_upper (n : Nat) : HeightAt 1 (exampleAt n) (16 * 2^(2^(n+3))) :=
  ⟨[],_,(Upper.bounded_sharp _ n).measured emptyNames⟩

theorem exact_height_bounds (n : Nat) :
    ∃ H, LeastHeight 1 (exampleAt n) H ∧ H ≤ 16 * 2^(2^(n+3)) ∧
      (2 ≤ n → 2^(2^(n-2)) + 2 ≤ H^(5*n)) ∧ (18 ≤ n → 2^(2^(n/2)) ≤ H) := by
  obtain ⟨H,hH⟩ := (height_upper n).least
  refine ⟨H,hH,hH.2 _ (height_upper n),height_lower hH.1,?_⟩
  obtain ⟨_,_,ht⟩ := height_one_iff.mp hH.1
  exact ht.witness_doubly_exponential

/-- A single root redex of linear size has bounded second-order height
and doubly exponential least first-order height. -/
theorem height_separation :
    ∃ C, ∀ n, (exampleAt n).nodes = 2*n+33 ∧
      ∃ K H, LeastHeight 2 (exampleAt n) K ∧ K ≤ C ∧ LeastHeight 1 (exampleAt n) H ∧
        (18 ≤ n → 2^(2^(n/2)) ≤ H) ∧ H ≤ 16 * 2^(2^(n+3)) := by
  obtain ⟨C,hC⟩ := second_order_bounded
  refine ⟨C,fun n => ?_⟩
  obtain ⟨H,hH,hu,_,hl⟩ := exact_height_bounds n
  obtain ⟨K,hK⟩ := (hC n).least
  exact ⟨(example_shape n).2.1,K,H,hK,hK.2 _ (hC n),hH,hl,hu⟩

/-- A discrete version of log₂ log₂ H₁(Nₙ) = n + O(log n). -/
theorem height_loglog (h : LeastHeight 1 (exampleAt n) H) (hn : 2 ≤ n) :
    n ≤ H.log2.log2 + n.log2 + 6 ∧ H.log2.log2 ≤ n + 3 := by
  have hlo := height_lower h.1 hn
  have hhi := h.2 _ (height_upper n)
  constructor
  · have hpow : 2^(2^(n-2)) < (2^(H.log2 + 1))^(5*n) :=
      Nat.lt_of_lt_of_le (show 2^(2^(n-2)) < H^(5*n) by omega)
        (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)
    rw [← Nat.pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hpow
    have hmul := Nat.mul_le_mul
      (show H.log2 + 1 ≤ 2^(H.log2.log2 + 1) from Nat.lt_log2_self)
      (Nat.mul_le_mul (by decide : 5 ≤ 2^3) (Nat.le_of_lt (Nat.lt_log2_self (n := n))))
    rw [← Nat.pow_add, ← Nat.pow_add] at hmul
    have e := Nat.lt_of_lt_of_le hpow hmul
    rw [Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at e
    omega
  · have hnz : H ≠ 0 := by
      intro eq
      rw [eq,Nat.zero_pow (by omega : 0 < 5*n)] at hlo
      exact Nat.not_succ_le_zero _ hlo
    rw [show (16:Nat) = 2^4 by rfl, ← Nat.pow_add] at hhi
    have hp : 4 + 2^(n+3) < 2^(n+4) := by
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n+3 by omega)
      rw [Nat.pow_succ 2 (n+3)]
      omega
    have hlt := Nat.lt_of_le_of_lt hhi (Nat.pow_lt_pow_right (by decide : 1 < 2) hp)
    have e := (Nat.log2_lt hnz).mpr hlt
    by_cases he : H.log2 = 0
    · simp [he]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt he).mpr e)

end FomegaCollapse
