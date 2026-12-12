import FomegaCollapse.Denote

/-! An interpreted derivation gives forward values, backward challenges,
and a uniform tracker for each. The typing clause uses the original term. -/
namespace FomegaCollapse
open Code

structure Strategy (V : List Kind) where
  fwd : Env Form V → List Point → Point
  bwd : Env Form V → List Point → Point → List Point
  up : Code
  down : Code

structure Wins (D : Frame Form) {V : List Kind} (Γ : OCtx V) (m : Tm)
    (A : Con V .star) (s : Strategy V) : Prop where
  fwd ⦃ρ : Env Form V⦄ ⦃p : List Point⦄ ⦃e r : Code⦄ :
    D.EnvReal ρ e → Gam.pReal (D.ctx Γ ρ) p r →
    (D.den A ρ).pos.real Dim.id (s.fwd ρ p) (s.up •ₐ e •ₐ r)
  bwd ⦃ρ : Env Form V⦄ ⦃p : List Point⦄ ⦃t : Point⦄ ⦃e r q : Code⦄ :
    D.EnvReal ρ e → Gam.pReal (D.ctx Γ ρ) p r → (D.den A ρ).neg.real Dim.id t q →
    Gam.nReal (D.ctx Γ ρ) (s.bwd ρ p t) (s.down •ₐ e •ₐ r •ₐ q)
  fwd_nat ⦃ρ : Env Form V⦄ ⦃p : List Point⦄ (u : Dim) :
    D.EnvOk ρ → Gam.pOk (D.ctx Γ ρ) p →
    (D.den A ρ).pos.act Dim.id u (s.fwd ρ p) =
      s.fwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p)
  bwd_nat ⦃ρ : Env Form V⦄ ⦃p : List Point⦄ ⦃t : Point⦄ (u : Dim) :
    D.EnvOk ρ → Gam.pOk (D.ctx Γ ρ) p → (D.den A ρ).neg.ok Dim.id t →
    Gam.nAct (D.ctx Γ ρ) u (s.bwd ρ p t) =
      s.bwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p) ((D.den A ρ).neg.act Dim.id u t)
  sound ⦃ρ : Env Form V⦄ ⦃p : List Point⦄ ⦃t : Point⦄ :
    D.EnvOk ρ → Gam.pOk (D.ctx Γ ρ) p → (D.den A ρ).neg.ok Dim.id t →
    Good (Gam.view (D.ctx Γ ρ) p (s.bwd ρ p t)) m
      ((D.den A ρ).observe Dim.id (s.fwd ρ p) t)

def Interp (D : Frame Form) {V : List Kind} (Γ : OCtx V) (m : Tm) (A : Con V .star) : Prop :=
  ∃ s, Wins D Γ m A s

namespace Wins
variable {D : Frame Form} {V : List Kind} {Γ : OCtx V} {m : Tm}
  {A : Con V .star} {s : Strategy V} {ρ : Env Form V} {p : List Point} {t : Point}

theorem fwd_ok (h : Wins D Γ m A s) (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) :
    (D.den A ρ).pos.ok Dim.id (s.fwd ρ p) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  exact ⟨_,h.fwd he hp⟩

theorem bwd_ok (h : Wins D Γ m A s) (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (ht : (D.den A ρ).neg.ok Dim.id t) : Gam.nOk (D.ctx Γ ρ) (s.bwd ρ p t) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  obtain ⟨_,ht⟩ := ht
  exact ⟨_,h.bwd he hp ht⟩
end Wins

namespace Interp
variable {D : Frame Form} {V : List Kind} {Γ : OCtx V} {m : Tm} {A B : Con V .star}

theorem conv (h : Interp D Γ m A) (e : A.Conv B) : Interp D Γ m B := by
  obtain ⟨s,h⟩ := h
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p r q he hp
    rw [← D.den_conv e he.ok]
    exact h.fwd he hp
  · intro ρ p t r q z he hp ht
    rw [← D.den_conv e he.ok] at ht
    exact h.bwd he hp ht
  · intro ρ p u he hp
    rw [← D.den_conv e he]
    exact h.fwd_nat u he hp
  · intro ρ p t u he hp ht
    rw [← D.den_conv e he] at ht ⊢
    exact h.bwd_nat u he hp ht
  · intro ρ p t he hp ht
    rw [← D.den_conv e he] at ht ⊢
    exact h.sound he hp ht

end Interp
end FomegaCollapse
