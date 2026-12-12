import FomegaCollapse.Form

namespace FomegaCollapse.Form
open Code

theorem singleton_valid (a : Code) : singleton.Valid a := by
  constructor
  · constructor
    · rintro u x ⟨_,hx⟩; exact Eq.symm hx
    · intros; rfl
    · intros; rfl
    · rintro u c i x y ⟨_,hx⟩ ⟨_,hy⟩
      cases i
      · exact Eq.symm hx
      · exact Eq.symm hy
    · intros; rfl
  · constructor <;> intros <;> rfl

theorem singleton_modest : singleton.Modest :=
  fun _ _ _ _ h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)

def atomCode := pair I (pair I (cl% (fun _u _x _y => ofTree .base)))

theorem atom_real : atom.Real atomCode where
  pos := singleton_valid _
  core := singleton_valid _
  pm := singleton_modest
  nm := singleton_modest
  nat := by intros; rfl
  read := by intros; simp [rc, atomCode, atom]

@[simp] theorem atom_pull (u : Dim) : atom.pull u = atom := rfl

end FomegaCollapse.Form
