import FomegaCollapse.UpperWitness

/-! A double-exponential upper bound for the n-fold iterator of the first
normal witness. The (n+1)-ary selector yields n links and includes n = 0. -/

namespace FomegaCollapse.Upper
open Tm
variable {V : World} {Γ : Ctx V} {n m : Nat}

def stage (V : World) (i : Fin n) : Ty V := side false (proj i)

theorem ht_stage (V : World) (i : Fin n) :
    (stage V i).ht ≤ 2 * scale n + n + 10 :=
  ht_side false (ht_proj_le i)

theorem stage_step {i j : Fin n} (e : i.val+1 = j.val)
    (hh : BHas (cap n) Γ (.var 1) (witnessTy V n)) :
    BHas (cap n) Γ (.var 1) (.arr (stage V j) (stage V i)) := by
  have eq : (Ty.arr (side true (Tpl.atom .top)) (side false (Tpl.atom .top))).sub
      (Sub.openAt (proj (V := V) i)) = .arr (stage V j) (stage V i) := by
    simp only [Ty.sub, sub_side, sub_atom, Sub.openAt, proj_side e, stage]
  have h₀ := ht_stage V i
  have h₁ := ht_stage V j
  have hb : (Ty.arr (stage V j) (stage V i)).ht ≤ cap n := by
    have := cap_ge n
    rw [Ty.ht]
    omega
  rw [← eq] at hb ⊢
  exact BHas.inst _ hh hb

theorem type_rep (i : Fin n) (hi : i.val+m < n)
    (hx : Γ[0]? = some (stage V (⟨i.val+m,hi⟩ : Fin n)))
    (hh : Γ[1]? = some (witnessTy V n)) :
    BHas (cap n) Γ (rep (.var 1) (.var 0) m) (stage V i) := by
  have hc := cap_ge n
  induction m generalizing i with
  | zero => exact .var hx (Nat.le_trans (ht_stage V i) (by omega))
  | succ m ih =>
    let j : Fin n := ⟨i.val+1,by omega⟩
    have hj : j.val+m < n := by dsimp [j]; omega
    have hstep := stage_step (i := i) (j := j) rfl
      (BHas.var hh (Nat.le_trans (ht_witnessTy V n) (by omega)))
    apply BHas.ap hstep
    apply ih j hj
    have he : (⟨j.val+m,hj⟩ : Fin n) = ⟨i.val+(m+1),hi⟩ :=
      Fin.ext (by dsimp [j]; omega)
    rwa [he]

def result (V : World) (n : Nat) : Ty V :=
  .arr (stage V (Fin.last n)) (stage V (0 : Fin (n+1)))

theorem type_num (V : World) (n : Nat) :
    BHas (cap (n+1)) [] (num n) (.arr (witnessTy V (n+1)) (result V n)) := by
  have h₀ := ht_stage V (Fin.last n)
  have h₁ := ht_stage V (0 : Fin (n+1))
  have h₂ := ht_witnessTy V (n+1)
  have hc := cap_ge (n+1)
  apply BHas.lam
  · apply BHas.lam
    · apply type_rep (m := n) (i := (0 : Fin (n+1))) (by simp)
      · simp [Fin.last]
      · rfl
    · rw [Ty.ht]
      omega
  · simp only [result, Ty.ht]
    omega

theorem bounded_sharp (V : World) (n : Nat) :
    BHas (16 * 2 ^ (2 ^ (n+3))) [] (.ap (num n) (witness 1)) (result V n) := by
  apply (BHas.ap (type_num V n) (type_witness V (Nat.succ_pos _))).mono
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem exists_bounded (V : World) (n : Nat) :
    ∃ A : Ty V, BHas (16 * 2 ^ (2 ^ (n+3))) [] (.ap (num n) (witness 1)) A :=
  ⟨result V n, bounded_sharp V n⟩

end FomegaCollapse.Upper
