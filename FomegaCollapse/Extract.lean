import FomegaCollapse.Strategy

namespace FomegaCollapse
open Code

namespace Interp
variable {D : Frame Form} [IsBase D] {V : List Kind} {Γ : OCtx V}
  {i : Nat} {A : Con V .star} {m : Tm}

/-- Projection of the matching positive point. All other variables receive
their default challenges. -/
theorem var (hx : Γ[i]? = some A) : Interp D Γ (.var i) A := by
  let s : Strategy V := {
    fwd := fun _ p => Gam.pGet p i
    bwd := fun ρ _ t => Gam.nPut (D.ctx Γ ρ) i t
    up := K •ₐ Gam.pGetCode i
    down := cl% (fun e _p t => Gam.nPutCode Γ.length i •ₐ (D.ctxCode Γ •ₐ e) •ₐ t)
  }
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p e r _ hp
    simpa only [s,K_app] using hp.pGet (D.ctx_get hx ρ)
  · intro ρ p t e r q he _ ht
    simpa [s] using (D.ctx_real Γ he).nPut (D.ctx_get hx ρ) ht
  · intro ρ p u _ hp
    exact (Gam.pGet_act hp (D.ctx_get hx ρ) u).symm
  · intro ρ p t u he _ _
    simpa only [s, D.ctx_nat Γ he u] using
      Gam.nPut_act (D.ctx_ok Γ he) (D.ctx_get hx ρ) u t
  · intro ρ p t _ hp _
    exact Gam.good_var hp (D.ctx_get hx ρ) t

theorem extract (h : Interp D Γ m A) :
    ∃ (Δ : Ctx Target.OnlyBase) (B : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Target.BinaryCtx Δ ∧ Target.Binary B ∧ Target.Mini Δ m B := by
  obtain ⟨s,h⟩ := h
  have he := D.baseOk V
  obtain ⟨_,hg⟩ := D.ctx_ok Γ he
  obtain ⟨_,ha⟩ := D.den_ok A he
  have hp := hg.pBase.ok
  have hn := ha.neg.tr.pt_ok Dim.id
  obtain ⟨Δ,B,hΔ,g,b,t⟩ := (h.sound he hp hn).binary
  rw [Gam.view_length hp (h.bwd_ok he hp hn), D.ctx_length] at hΔ
  exact ⟨Δ,B,hΔ,g,b,t⟩

end Interp
end FomegaCollapse
