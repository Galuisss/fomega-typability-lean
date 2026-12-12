import FomegaCollapse.Atom
import FomegaCollapse.FormBlend
import FomegaCollapse.Implication
import FomegaCollapse.Quantified

/-! A single small universe of formulas. Realizers of a formula realize
its operations. The formula itself is not identified with its realizer. -/
namespace FomegaCollapse
open Code

namespace Form
noncomputable section

def formulas : Fam Form where
  real _ := Real
  pt _ := atom
  act _ v A := A.pull v
  glue _ := blend

theorem stable (u : Dim) : formulas.pull u = formulas := rfl

def universeCode := pair (K •ₐ atomCode)
  (pair (K •ₐ (cl% (fun v a => pullCode •ₐ a •ₐ v))) (K •ₐ blendCode))

theorem universe_valid : formulas.Valid universeCode where
  laws := by
    constructor
    · intro u x _; exact x.pull_id
    · intro u v w x _; exact x.pull_comp v w
    · intro u v; exact atom_pull v
    · intro u c i x y _ _
      change (blend c x y).pull _ = _
      rw [blend_pull_inl x y (Dim.face_self _ _), Dim.ins_face, Form.pull_id]
    · intro u v c d e x y _ _
      exact blend_pull_inr x y e
  tr := by
    constructor
    · intro u
      simp only [formulas,Fam.baseCode,universeCode,fst_pair,K_app]
      exact atom_real
    · intro u v x p hx
      change x.Real p at hx
      simp only [formulas,Fam.actCode,universeCode,fst_pair,snd_pair,K_app,B_app,C_app,I_app]
      exact hx.pull v
    · intro u c x y p q hx hy
      change x.Real p at hx
      change y.Real q at hy
      simp only [formulas,Fam.glueCode,universeCode,snd_pair,K_app]
      exact hx.blend hy c

theorem function_of_pi {X : Type} (A : Fam X) {f : Dim → X → Form} {p : Code}
    (hf : Fam.PiReal A (fun _ _ => formulas) Dim.id f p) :
    Function A f p where
  app := by
    intro v x q hx
    exact hf.app v (by simpa using hx)
  nat := by
    intro v w x hx
    have h := hf.nat v w (x:=x) (by simpa using hx)
    rw [Dim.id_comp] at h
    exact h

end
end Form

noncomputable def model : Frame Form where
  space := Fam.kinds Form.formulas
  code := Fam.kindCode Form.universeCode
  valid := Fam.kinds_valid Form.universe_valid Form.stable
  stable := Fam.kinds_stable Form.stable
  pi _ _ := rfl
  arr := Form.arr
  arrCode := Form.arrCode
  arr_real := by
    intro x y p q hx hy
    exact Form.Real.arr hx hy
  arr_nat := by
    intro u x y _ _
    exact Form.pull_arr x y u
  all j := Form.all (Form.formulas.kinds j)
  allCode j := Form.allCode •ₐ Fam.kindCode Form.universeCode j
  all_real := by
    intro j f p hf
    exact Form.Real.all (Fam.kinds_valid Form.universe_valid Form.stable j)
      (Form.function_of_pi (Form.formulas.kinds j) hf)
  all_nat := by
    intro j u f _
    exact Form.pull_all (Fam.kinds_stable Form.stable j) f u

instance : IsBase model where
  real _ _ := Iff.rfl
  act _ _ := rfl

instance : IsArr model where
  eq _ _ := rfl

instance : IsAll model where
  eq _ _ := rfl

end FomegaCollapse
