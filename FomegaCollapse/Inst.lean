import FomegaCollapse.Strategy
import FomegaCollapse.Quantified

namespace FomegaCollapse
open Code Fam
noncomputable section

namespace Form

variable {X : Type} {A : Fam X} {f : Dim → X → Form} {a p : Code}
  {x : X} {y t : Point} {q r : Code}

/-- A universal strategy is evaluated at the selected constructor. -/
def instP (A : Fam X) (f : Dim → X → Form) (x : X) (y : Point) : Point :=
  (allP A f).unpack Dim.id y Dim.id x

/-- The challenge supplies the same constructor and leaves its private block unused. -/
def instN (A : Fam X) (f : Dim → X → Form) (x : X) (t : Point) : Point :=
  (all A f).core.raiseN Dim.id ((allN A f).embed Dim.id (x,t))

theorem Function.instP_real (hf : Function A f p)
    (hx : A.real Dim.id x q) (hy : (all A f).pos.real Dim.id y r) :
    (f Dim.id x).pos.real Dim.id (instP A f x y) (r •ₐ ofDim Dim.id •ₐ q) :=
  allP_eval (hf.allP_modest.unpack_real hy) hx

theorem inst_pair_ok (hx : A.ok Dim.id x) (ht : (f Dim.id x).neg.ok Dim.id t) :
    (allN A f).ok Dim.id (x,t) := by
  rw [allN, sigma_ok]
  exact ⟨hx, ht⟩

theorem Function.instN_real (hf : Function A f p) (ha : A.Valid a)
    (hx : A.real Dim.id x q) (ht : (f Dim.id x).neg.real Dim.id t r) :
    (all A f).neg.real Dim.id (instN A f x t)
      (raiseNCode •ₐ nc (allCode •ₐ a •ₐ p) •ₐ ofDim Dim.id •ₐ pair q r) := by
  have hn : (allN A f).real Dim.id (x,t) (pair q r) := sigma_real hx ht
  exact (Real.all ha hf).core.raiseN_real (real_embed hn)

theorem Function.instN_ok (hf : Function A f p) (ha : A.Valid a)
    (hx : A.ok Dim.id x) (ht : (f Dim.id x).neg.ok Dim.id t) :
    (all A f).neg.ok Dim.id (instN A f x t) :=
  (Real.all ha hf).core.raiseN_ok (ok_embed (inst_pair_ok hx ht))

theorem Function.instP_nat (hf : Function A f p) (ha : A.Valid a)
    (hs : ∀ u, A.pull u = A) (u : Dim) (hx : A.ok Dim.id x)
    (hy : (all A f).pos.ok Dim.id y) :
    (f Dim.id x).pos.act Dim.id u (instP A f x y) =
      instP A (fun v => f (u ≫ᵈ v)) (A.act Dim.id u x) ((all A f).pos.act Dim.id u y) := by
  obtain ⟨r,g,hg,rfl⟩ := hy
  have hg' : (allP A f).ok Dim.id g := ⟨r,hg⟩
  have hgu := (hf.allP_valid ha).tr.act_ok u hg'
  rw [Dim.id_comp] at hgu
  change (allP A f).ok u (fun w => g (u ≫ᵈ w)) at hgu
  unfold instP
  rw [hf.allP_modest.unpack_embed hg', hf.allP_act ha u hg',
      ← pull_allP hs f u, unpack_pull, Dim.comp_id, Dim.id_comp,
      hf.allP_modest.unpack_embed hgu]
  simpa only [Dim.id_comp, Dim.comp_id, allP, pi_act] using allP_nat u hg' hx

theorem Function.instN_nat (hf : Function A f p) (ha : A.Valid a)
    (hs : ∀ u, A.pull u = A) (u : Dim) (hx : A.ok Dim.id x)
    (ht : (f Dim.id x).neg.ok Dim.id t) :
    (all A f).neg.act Dim.id u (instN A f x t) =
      instN A (fun v => f (u ≫ᵈ v)) (A.act Dim.id u x) ((f Dim.id x).neg.act Dim.id u t) := by
  have hn := inst_pair_ok hx ht
  unfold instN neg
  rw [(Real.all ha hf).core.raiseN_act u (ok_embed hn), hf.allN_act ha u hn,
    ← pull_all hs f u, ← pull_allN hs f u, pull_core, raiseN_pull, embed_pull,
    Dim.id_comp, Dim.comp_id]
  rfl

theorem Function.inst_good (hf : Function A f p) (ha : A.Valid a)
    {Γ : List Tree} {m : Tm} (hx : A.ok Dim.id x)
    (hy : (all A f).pos.ok Dim.id y) (ht : (f Dim.id x).neg.ok Dim.id t)
    (h : Good Γ m ((all A f).observe Dim.id y (instN A f x t))) :
    Good Γ m ((f Dim.id x).observe Dim.id (instP A f x y) t) := by
  obtain ⟨r,g,hg,rfl⟩ := hy
  have hg' : (allP A f).ok Dim.id g := ⟨r,hg⟩
  have hn := inst_pair_ok hx ht
  have h' := (Real.all ha hf).good_raise (ok_embed hg') (ok_embed hn) h
  rw [hf.all_read hg' hn] at h'
  rw [instP, hf.allP_modest.unpack_embed hg']
  exact h'

end Form

namespace Interp

variable {D : Frame Form} {V : List Kind} {Γ : OCtx V} {m : Tm} {j : Kind}
  {a : Con (j :: V) .star}

private def instStrategy (D : Frame Form) (s : Strategy V)
    (a : Con (j :: V) .star) (b : Con V j) : Strategy V where
  fwd ρ p := Form.instP (D.space j) (D.body a ρ) (D.eval b ρ) (s.fwd ρ p)
  bwd ρ p t := s.bwd ρ p (Form.instN (D.space j) (D.body a ρ) (D.eval b ρ) t)
  up := cl% (fun e r => s.up •ₐ e •ₐ r •ₐ ofDim Dim.id •ₐ (D.evalCode b •ₐ e))
  down := cl% (fun e r q => s.down •ₐ e •ₐ r •ₐ
    (raiseNCode •ₐ (fst •ₐ (snd •ₐ (Form.allCode •ₐ D.code j •ₐ
      (D.closeCode V (D.evalCode a) •ₐ e)))) •ₐ ofDim Dim.id •ₐ pair (D.evalCode b •ₐ e) q))

private theorem inst_target (D : Frame Form) (a : Con (j :: V) .star) (b : Con V j)
    {ρ : Env Form V} (hρ : D.EnvOk ρ) :
    D.den (a.openAt b) ρ = D.body a ρ Dim.id (D.eval b ρ) := by
  rw [D.den_open a b hρ, D.body_app _ _ _ (D.eval_ok b hρ), hρ.act_id]

theorem inst [IsBase D] [IsAll D] (b : Con V j)
    (h : Interp D Γ m (.all j a)) : Interp D Γ m (a.openAt b) := by
  obtain ⟨s,h⟩ := h
  refine ⟨instStrategy D s a b, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p e r he hp
    have hy := h.fwd he hp
    rw [D.den_all] at hy
    rw [inst_target D a b he.ok]
    simpa [instStrategy] using
      (D.close_func a he).instP_real (D.eval_real b he) hy
  · intro ρ p t e r q he hp ht
    rw [inst_target D a b he.ok] at ht
    have hn := (D.close_func a he).instN_real (D.valid j) (D.eval_real b he) ht
    rw [← D.den_all] at hn
    simpa [instStrategy, Form.nc] using h.bwd he hp hn
  · intro ρ p u he hp
    obtain ⟨e,hr⟩ := he.real
    have hy := h.fwd_ok he hp
    have hv := h.fwd_nat u he hp
    rw [D.den_all] at hy hv
    dsimp only [instStrategy]
    rw [inst_target D a b he, D.body_act a he u, ← D.eval_nat b he u, ← hv]
    exact (D.close_func a hr).instP_nat (D.valid j) (D.stable j) u (D.eval_ok b he) hy
  · intro ρ p t u he hp ht
    obtain ⟨e,hr⟩ := he.real
    rw [inst_target D a b he] at ht ⊢
    have hf := D.close_func a hr
    have hn := hf.instN_ok (D.valid j) (D.eval_ok b he) ht
    rw [← D.den_all] at hn
    have hv := h.bwd_nat u he hp hn
    rw [D.den_all, hf.instN_nat (D.valid j) (D.stable j) u (D.eval_ok b he) ht] at hv
    dsimp only [instStrategy]
    rw [D.body_act a he u, ← D.eval_nat b he u]
    exact hv
  · intro ρ p t he hp ht
    obtain ⟨e,hr⟩ := he.real
    rw [inst_target D a b he] at ht ⊢
    have hf := D.close_func a hr
    have hn := hf.instN_ok (D.valid j) (D.eval_ok b he) ht
    rw [← D.den_all] at hn
    have hg := h.sound he hp hn
    have hy := h.fwd_ok he hp
    rw [D.den_all] at hg hy
    exact hf.inst_good (D.valid j) (D.eval_ok b he) hy ht hg

end Interp
end
end FomegaCollapse
