import FomegaCollapse.Arrow
import FomegaCollapse.Denote

namespace FomegaCollapse
class IsArr (D : Frame Form) : Prop where
  eq (A B : Form) : D.arr A B = A.arr B

@[simp] theorem Frame.den_arr (D : Frame Form) [IsArr D] {V}
    (a b : Con V .star) (ρ : Env Form V) :
    D.den (.arr a b) ρ = (D.den a ρ).arr (D.den b ρ) := by
  rw [← IsArr.eq (D := D)]
  rfl

end FomegaCollapse
