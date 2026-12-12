import FomegaCollapse.SpineStep
import FomegaCollapse.RankRules

/-! A fixed substitution adds a constant to the height of an unnormalized
constructor. Eliminating descending orders turns this linear bound into a tower. -/

namespace FomegaCollapse.Spine

variable {V : List Kind} {k : Kind} {r : Nat} {s z : KSub V V}

theorem safe_of_fits {A : Con V k} (h : A.Fits r) : Safe r A := by
  induction A with
  | var => trivial
  | ap f x ih jh => exact ⟨ih h.1,jh h.2,fun _ => h.1.order⟩
  | lam _ ih => exact ih h.2
  | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ _ ih => exact ih h.2

theorem iterate_fits {A : Con V k} (ha : A.Fits r) (hs : KSub.Fits r s) (n : Nat) :
    (iterate s n A).Fits r := by
  induction n with
  | zero => exact ha
  | succ _ ih => exact ih.sub hs

theorem iterate_sub (s : KSub V V) (n : Nat) (A : Con V k) :
    iterate s n (A.sub s) = (iterate s n A).sub s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, iterate_succ, ih]

theorem bound {A : Con V .star} (ha : A.Fits r) (hs : KSub.Fits r s) (hz : KSub.Fits r z) :
    ∃ a b : Nat, ∀ n : Nat, value ((iterate s n A).sub z) ≤ tower r (a + b * n) := by
  obtain ⟨b,hb⟩ := sub_bound s
  obtain ⟨c,hc⟩ := sub_bound z
  refine ⟨height A + c, b, fun n => ?_⟩
  apply Nat.le_trans (value_le_tower (safe_of_fits ((iterate_fits ha hs n).sub hz)))
  apply tower_mono
  apply Nat.le_trans (sub_height _ _ hc)
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right (iterate_height A hb n) c

theorem tower_strict (r : Nat) {m n : Nat} (h : m < n) : tower r m < tower r n := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [tower_succ, tower_succ]
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (n := 2) (by decide) ih)
    rw [Nat.pow_succ]
    have : 0 < 2 ^ tower r m := Nat.pow_pos (by decide)
    omega

theorem exceed (r a b : Nat) : ∃ n, tower r (a + b * n) < tower (r+1) n := by
  let m := a + (b + b) + 1
  have hm : 0 < m := Nat.zero_lt_succ _
  refine ⟨m + m, ?_⟩
  rw [← tower_push]
  apply tower_strict
  calc
    a + b * (m + m) ≤ (a + (b + b)) * m := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a hm) _
    _ < m * m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hm
    _ < 2 ^ (m + m) := by
      rw [Nat.pow_add]
      exact Nat.mul_self_lt_mul_self Nat.lt_two_pow_self

end FomegaCollapse.Spine
