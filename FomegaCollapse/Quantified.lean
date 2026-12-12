import FomegaCollapse.Forall
import FomegaCollapse.Denote

namespace FomegaCollapse
class IsAll (D : Frame Form) : Prop where
  eq (j : Kind) (f : Dim → Val Form j → Form) : D.all j f = Form.all (D.space j) f

namespace Frame
open Code

variable (D : Frame Form) {V : List Kind} {j : Kind} {ρ : Env Form V} {e : Code}
noncomputable def body (a : Con (j::V) .star) (ρ : Env Form V) :
    Dim → Val Form j → Form := D.close (D.eval a) ρ

theorem den_all [IsAll D] (a : Con (j::V) .star) (ρ : Env Form V) :
    D.den (.all j a) ρ = Form.all (D.space j) (D.body a ρ) := by
  rw [← IsAll.eq (D := D)]
  rfl

theorem body_app (a : Con (j::V) .star) (ρ : Env Form V) (u : Dim)
    {x : Val Form j} (hx : (D.space j).ok Dim.id x) :
    D.body a ρ u x = D.den a ((D.actEnv ρ u).cons x) :=
  D.close_app _ _ _ hx

theorem body_act (a : Con (j::V) .star) (hρ : D.EnvOk ρ) (u : Dim) :
    D.body a (D.actEnv ρ u) = (fun v => D.body a ρ (u ≫ᵈ v)) := by
  funext v x
  simp only [body, close, hρ.act_comp]
  rfl

theorem toFunction [IsBase D] {f : Dim → Val Form j → Form} {p : Code}
    (hf : (D.space (.arr j .star)).real Dim.id f p) :
    Form.Function (D.space j) f p where
  app := by
    intro v x q hx
    have h := (fun_real hf).app v (x := x) (q := q) (by simpa using hx)
    exact (IsBase.real (D := D) _ _).mp h
  nat := by
    intro v w x hx
    rw [← IsBase.act (D := D)]
    have h := (fun_real hf).nat v w (x := x) (by simpa using hx)
    simp only [Dim.id_comp] at h
    exact h

theorem close_func [IsBase D] (a : Con (j::V) .star) (hρ : D.EnvReal ρ e) :
    Form.Function (D.space j) (D.body a ρ) (D.closeCode V (D.evalCode a) •ₐ e) :=
  D.toFunction ((D.eval_tracks a).close.real hρ)

end Frame
end FomegaCollapse
