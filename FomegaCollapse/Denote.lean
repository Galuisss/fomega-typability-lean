import FomegaCollapse.SourceLaws
import FomegaCollapse.Context

namespace FomegaCollapse

class IsBase (D : Frame Form) : Prop where
  real (A : Form) (a : Code) : (D.space .star).real Dim.id A a ↔ A.Real a
  act (A : Form) (u : Dim) : (D.space .star).act Dim.id u A = A.pull u

namespace Frame
open Code

variable (D : Frame Form) {V : List Kind} {j : Kind} {ρ : Env Form V} {e : Code}

noncomputable def den (A : Con V .star) (ρ : Env Form V) : Form := D.eval A ρ

noncomputable def ctx (Γ : OCtx V) (ρ : Env Form V) : Gam :=
  Γ.map (fun A => D.den A ρ)

def ctxCode : OCtx V → Code
  | [] => cl% (fun _e => I)
  | A :: Γ => cl% (fun x => pair (D.evalCode A •ₐ x) (ctxCode Γ •ₐ x))

def baseEnv (V : List Kind) : Env Form V := fun ⦃i⦄ _ => (D.space i).pt Dim.id

theorem baseOk (V : List Kind) : D.EnvOk (D.baseEnv V) :=
  fun i _ => (D.valid i).tr.pt_ok Dim.id

@[simp] theorem den_wk (A : Con V .star) (ρ : Env Form V) (x : Val Form j) :
    D.den (A.ren KRen.wk) (ρ.cons x) = D.den A ρ := D.eval_wk A ρ x

theorem den_open (A : Con (j :: V) .star) (B : Con V j) (hρ : D.EnvOk ρ) :
    D.den (A.openAt B) ρ = D.den A (ρ.cons (D.eval B ρ)) := D.eval_open A B hρ

theorem den_conv {A B : Con V .star} (h : Con.Conv A B) (hρ : D.EnvOk ρ) :
    D.den A ρ = D.den B ρ := D.eval_conv h hρ

@[simp] theorem ctx_nil (ρ : Env Form V) : D.ctx [] ρ = [] := rfl

@[simp] theorem ctx_cons (A : Con V .star) (Γ : OCtx V) (ρ : Env Form V) :
    D.ctx (A :: Γ) ρ = D.den A ρ :: D.ctx Γ ρ := rfl

@[simp] theorem ctx_length (Γ : OCtx V) (ρ : Env Form V) :
    (D.ctx Γ ρ).length = Γ.length := by simp [ctx]

theorem ctx_get {Γ : OCtx V} {A : Con V .star} {i : Nat}
    (h : Γ[i]? = some A) (ρ : Env Form V) :
    (D.ctx Γ ρ)[i]? = some (D.den A ρ) := by
  simp [ctx, List.getElem?_map, h]

@[simp] theorem ctx_wk (Γ : OCtx V) (ρ : Env Form V) (x : Val Form j) :
    D.ctx (OCtx.wk Γ j) (ρ.cons x) = D.ctx Γ ρ := by
  simp only [ctx, OCtx.wk, List.map_map, Function.comp_def, den_wk]

variable [IsBase D]

theorem den_real (A : Con V .star) (hρ : D.EnvReal ρ e) :
    (D.den A ρ).Real (D.evalCode A •ₐ e) :=
  (IsBase.real (D := D) _ _).mp (D.eval_real A hρ)

theorem den_ok (A : Con V .star) (hρ : D.EnvOk ρ) : (D.den A ρ).Ok := by
  obtain ⟨_,h⟩ := hρ.real
  exact ⟨_, D.den_real A h⟩

theorem den_nat (A : Con V .star) (hρ : D.EnvOk ρ) (u : Dim) :
    (D.den A ρ).pull u = D.den A (D.actEnv ρ u) := by
  rw [← IsBase.act (D := D)]
  exact D.eval_nat A hρ u

theorem ctx_real (Γ : OCtx V) (hρ : D.EnvReal ρ e) :
    Gam.real (D.ctx Γ ρ) (D.ctxCode Γ •ₐ e) := by
  induction Γ with
  | nil => trivial
  | cons a Γ ih =>
    simp only [ctx_cons, Gam.real, ctxCode, B_app, S_app, I_app,
      mk_app, fst_pair, snd_pair]
    exact ⟨D.den_real a hρ, ih⟩

theorem ctx_ok (Γ : OCtx V) (hρ : D.EnvOk ρ) : Gam.ok (D.ctx Γ ρ) := by
  obtain ⟨_,h⟩ := hρ.real
  exact ⟨_, D.ctx_real Γ h⟩

theorem ctx_nat (Γ : OCtx V) (hρ : D.EnvOk ρ) (u : Dim) :
    Gam.pull (D.ctx Γ ρ) u = D.ctx Γ (D.actEnv ρ u) := by
  simp only [ctx, Gam.pull, List.map_map, Function.comp_def, fun a => D.den_nat a hρ u]

end Frame
end FomegaCollapse
