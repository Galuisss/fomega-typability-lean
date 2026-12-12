import FomegaCollapse.Strategy
import FomegaCollapse.Quantified

/-! Interpreting generalization. The constructor in a challenge lives at
the private extension. Its representative is immaterial because every
component of the returned environment is modest. -/

namespace FomegaCollapse
open Code Dim
noncomputable section
open Classical

namespace Gen
variable {V : List Kind} {j : Kind}
def sectionAt (D : Frame Form) (Γ : OCtx V) (s : Strategy (j::V))
    (ρ : Env Form V) (p : List Point) (v : Dim) (x : Val Form j) : Point :=
  if (D.space j).ok Dim.id x then
    s.fwd ((D.actEnv ρ v).cons x) (Gam.pAct (D.ctx Γ ρ) v p)
  else default

def demand (D : Frame Form) (Γ : OCtx V) (s : Strategy (j::V))
    (ρ : Env Form V) (p : List Point) (n : Val Form j × Point) : List Point :=
  Gam.hide (D.ctx Γ ρ)
    (s.bwd ((D.actEnv ρ wk).cons n.1) (Gam.pAct (D.ctx Γ ρ) wk p) n.2)

def up (D : Frame Form) (Γ : OCtx V) (s : Strategy (j::V)) : Code :=
  cl% (fun e r v x =>
    s.up •ₐ pair x (D.actEnvCode V •ₐ e •ₐ v)
      •ₐ (Gam.pActCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ v •ₐ r))

def down (D : Frame Form) (Γ : OCtx V) (s : Strategy (j::V)) : Code :=
  cl% (fun e r q =>
    let g := D.ctxCode Γ •ₐ e
    Gam.hideCode Γ.length •ₐ g
      •ₐ (s.down •ₐ pair (fst •ₐ q) (D.actEnvCode V •ₐ e •ₐ ofDim wk)
        •ₐ (Gam.pActCode Γ.length •ₐ g •ₐ ofDim wk •ₐ r) •ₐ (snd •ₐ q)))

def strategy (D : Frame Form) (Γ : OCtx V) (a : Con (j::V) .star)
    (s : Strategy (j::V)) : Strategy V where
  fwd ρ p := (Form.allP (D.space j) (D.body a ρ)).embed Dim.id (sectionAt D Γ s ρ p)
  bwd ρ p t := demand D Γ s ρ p ((Form.allN (D.space j) (D.body a ρ)).unpack wk t)
  up := up D Γ s
  down := down D Γ s

variable {D : Frame Form} [IsBase D] {Γ : OCtx V} {a : Con (j::V) .star}
  {m : Tm} {s : Strategy (j::V)} {ρ : Env Form V} {p : List Point} {e r q : Code}
  {u : Dim} {x : Val Form j} {t : Point} {n n' : Val Form j × Point}

private theorem pAct_real (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (v : Dim) (x : Val Form j) :
    Gam.pReal (D.ctx (OCtx.wk Γ j) ((D.actEnv ρ v).cons x))
      (Gam.pAct (D.ctx Γ ρ) v p)
      (Gam.pActCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ ofDim v •ₐ r) := by
  simpa only [D.ctx_length, D.ctx_wk, D.ctx_nat Γ he.ok] using (D.ctx_real Γ he).pAct v hp

private theorem pAct_ok (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (v : Dim) (x : Val Form j) :
    Gam.pOk (D.ctx (OCtx.wk Γ j) ((D.actEnv ρ v).cons x)) (Gam.pAct (D.ctx Γ ρ) v p) := by
  simpa only [D.ctx_wk, D.ctx_nat Γ he] using (D.ctx_ok Γ he).pAct v hp

private theorem section_act (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (v w : Dim) :
    sectionAt D Γ s (D.actEnv ρ v) (Gam.pAct (D.ctx Γ ρ) v p) w =
      sectionAt D Γ s ρ p (v ≫ᵈ w) := by
  funext x
  simp only [sectionAt, he.act_comp, ← D.ctx_nat Γ he, Gam.pAct_comp (D.ctx_ok Γ he) _ _ hp]

theorem section_real (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r) :
    (Form.allP (D.space j) (D.body a ρ)).real Dim.id (sectionAt D Γ s ρ p)
      (up D Γ s •ₐ e •ₐ r) := by
  apply Fam.pi_real.mpr
  constructor
  · intro v x q hx
    rw [D.real_at j _] at hx
    have hx' : (D.space j).ok Dim.id x := ⟨q,hx⟩
    rw [Dim.id_comp, D.body_app _ _ _ hx']
    simpa [sectionAt, hx', up] using h.fwd ((he.act v).cons hx) (pAct_real he hp v x)
  · intro v w x hx
    rw [D.ok_at j _] at hx
    rw [D.act_at j (Dim.id ≫ᵈ v), Dim.id_comp, D.body_app _ _ _ hx]
    have eq := h.fwd_nat w ((he.ok.act v).cons hx) (pAct_ok he.ok hp.ok v x)
    rw [D.actEnv_cons, he.ok.act_comp, D.ctx_wk, ← D.ctx_nat Γ he.ok,
      Gam.pAct_comp (D.ctx_ok Γ he.ok) _ _ hp.ok] at eq
    simpa only [sectionAt, hx, D.act_ok w hx, ↓reduceIte] using eq
  · intro v x hx
    rw [D.ok_at j _] at hx
    exact ite_eq_right hx

theorem section_ok (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) :
    (Form.allP (D.space j) (D.body a ρ)).ok Dim.id (sectionAt D Γ s ρ p) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  exact ⟨_,section_real h he hp⟩

theorem fwd_nat (h : Wins D (OCtx.wk Γ j) m a s) (u : Dim)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) :
    (Form.all (D.space j) (D.body a ρ)).pos.act Dim.id u ((strategy D Γ a s).fwd ρ p) =
      (strategy D Γ a s).fwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p) := by
  obtain ⟨_,hr⟩ := he.real
  simp only [strategy, (D.close_func a hr).allP_act (D.valid j) u (section_ok h he hp),
    D.body_act a he, ← Form.pull_allP (D.stable j), Fam.embed_pull, Dim.id_comp, Dim.comp_id]
  exact congrArg _ (funext (section_act (s := s) he hp u)).symm

theorem demand_real (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (hn : (Form.allN (D.space j) (D.body a ρ)).real wk n q) :
    Gam.nReal (D.ctx Γ ρ) (demand D Γ s ρ p n) (down D Γ s •ₐ e •ₐ r •ₐ q) := by
  have hx := hn.1
  change (D.space j).real wk n.1 (fst •ₐ q) at hx
  rw [D.real_at j wk] at hx
  have ht := hn.2
  change (D.body a ρ wk n.1).neg.real Dim.id n.2 (snd •ₐ q) at ht
  rw [D.body_app _ _ _ ⟨_,hx⟩] at ht
  have hb := h.bwd ((he.act wk).cons hx) (pAct_real he hp wk n.1) ht
  rw [D.ctx_wk, ← D.ctx_nat Γ he.ok] at hb
  simpa [demand, down] using (D.ctx_real Γ he).hide hb

theorem demand_eq (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hn : (Form.allN (D.space j) (D.body a ρ)).ok wk n)
    (eq : (Form.allN (D.space j) (D.body a ρ)).embed wk n =
      (Form.allN (D.space j) (D.body a ρ)).embed wk n') :
    demand D Γ s ρ p n = demand D Γ s ρ p n' := by
  obtain ⟨_,hr⟩ := he.real
  obtain ⟨_,hs⟩ := hp
  refine Fam.embed_eq _ (demand D Γ s ρ p) ?_ hn eq
  intro x y c hx hy
  exact (D.ctx_ok Γ he).nModest (demand_real h hr hs hx) (demand_real h hr hs hy)

theorem bwd_embed (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hn : (Form.allN (D.space j) (D.body a ρ)).ok wk n) :
    (strategy D Γ a s).bwd ρ p ((Form.allN (D.space j) (D.body a ρ)).embed wk n) =
      demand D Γ s ρ p n :=
  demand_eq h he hp (Fam.unpack_ok _ (Fam.ok_embed hn)) (Fam.embed_unpack _ (Fam.ok_embed hn))

theorem bwd_real (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (ht : (Form.all (D.space j) (D.body a ρ)).neg.real Dim.id t q) :
    Gam.nReal (D.ctx Γ ρ) ((strategy D Γ a s).bwd ρ p t) (down D Γ s •ₐ e •ₐ r •ₐ q) := by
  change (Form.allN (D.space j) (D.body a ρ)).pack.real (Dim.id ≫ᵈ wk) t q at ht
  rw [Dim.id_comp] at ht
  obtain ⟨n,hn,rfl⟩ := ht
  rw [bwd_embed h he.ok hp.ok ⟨_,hn⟩]
  exact demand_real h he hp hn

omit [IsBase D] in
private theorem challenge (hn : (Form.allN (D.space j) (D.body a ρ)).ok wk n) :
    (D.space j).ok Dim.id n.1 ∧
    (D.den a ((D.actEnv ρ wk).cons n.1)).neg.ok Dim.id n.2 := by
  rw [Form.allN, Fam.sigma_ok, D.ok_at j wk] at hn
  rw [D.body_app _ _ _ hn.1] at hn
  exact hn

private theorem act_demand (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hn : (Form.allN (D.space j) (D.body a ρ)).ok wk n) (u : Dim) :
    Gam.nAct (D.ctx Γ ρ) u (demand D Γ s ρ p n) =
      demand D Γ s (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p)
        ((Form.allN (D.space j) (D.body a ρ)).act wk (Dim.lift u) n) := by
  obtain ⟨hx,ht⟩ := challenge hn
  have hw := ((he.act wk).cons hx)
  have hp' := pAct_ok he hp wk n.1
  have hok := h.bwd_ok hw hp' ht
  have hnat := h.bwd_nat (Dim.lift u) hw hp' ht
  rw [D.ctx_wk, ← D.ctx_nat Γ he] at hok hnat
  rw [D.actEnv_cons, he.act_comp, wk_lift, Gam.pAct_comp (D.ctx_ok Γ he) _ _ hp,
    wk_lift] at hnat
  simp only [demand, Gam.hide_act (D.ctx_ok Γ he) u hok, hnat, Form.allN, Fam.sigma,
    D.act_at j wk, D.body_app a ρ wk hx, he.act_comp, ← D.ctx_nat Γ he,
    Gam.pAct_comp (D.ctx_ok Γ he) _ _ hp]

theorem bwd_nat (h : Wins D (OCtx.wk Γ j) m a s) (u : Dim)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (ht : (Form.all (D.space j) (D.body a ρ)).neg.ok Dim.id t) :
    Gam.nAct (D.ctx Γ ρ) u ((strategy D Γ a s).bwd ρ p t) =
      (strategy D Γ a s).bwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p)
        ((Form.all (D.space j) (D.body a ρ)).neg.act Dim.id u t) := by
  let N := Form.allN (D.space j) (D.body a ρ)
  change N.pack.ok (Dim.id ≫ᵈ wk) t at ht
  rw [Dim.id_comp] at ht
  obtain ⟨q,n,hn,rfl⟩ := ht
  have hn₀ : N.ok wk n := ⟨_,hn⟩
  obtain ⟨_,hr⟩ := he.real
  have hv := (D.close_func a hr).allN_valid (D.valid j)
  have ht' : (Form.allN (D.space j) (D.body a (D.actEnv ρ u))).ok wk
      (N.act wk (Dim.lift u) n) := by
    rw [D.body_act _ he, ← Form.pull_allN (D.stable j), Fam.pull_ok, ← wk_lift]
    exact hv.tr.act_ok _ hn₀
  have hp' : Gam.pOk (D.ctx Γ (D.actEnv ρ u)) (Gam.pAct (D.ctx Γ ρ) u p) := by
    rw [← D.ctx_nat Γ he]
    exact (D.ctx_ok Γ he).pAct u hp
  have eq : (Form.all (D.space j) (D.body a ρ)).neg.act Dim.id u (N.embed wk n) =
      (Form.allN (D.space j) (D.body a (D.actEnv ρ u))).embed wk
        (N.act wk (Dim.lift u) n) := by
    change N.pack.act (Dim.id ≫ᵈ wk) (Dim.lift u) (N.embed wk n) = _
    rw [Dim.id_comp, D.body_act _ he, ← Form.pull_allN (D.stable j), Fam.embed_pull, ← wk_lift u]
    exact hv.act_embed _ hn₀
  rw [eq, bwd_embed h he hp hn₀, bwd_embed h (he.act u) hp' ht']
  exact act_demand h he hp hn₀ u

theorem sound (h : Wins D (OCtx.wk Γ j) m a s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (ht : (Form.all (D.space j) (D.body a ρ)).neg.ok Dim.id t) :
    Good (Gam.view (D.ctx Γ ρ) p ((strategy D Γ a s).bwd ρ p t)) m
      ((Form.all (D.space j) (D.body a ρ)).observe Dim.id ((strategy D Γ a s).fwd ρ p) t) := by
  change (Form.allN (D.space j) (D.body a ρ)).pack.ok (Dim.id ≫ᵈ wk) t at ht
  rw [Dim.id_comp] at ht
  obtain ⟨q,n,hn,rfl⟩ := ht
  have hn₀ : (Form.allN (D.space j) (D.body a ρ)).ok wk n := ⟨_,hn⟩
  obtain ⟨hx,ht⟩ := challenge hn₀
  have hw := (he.act wk).cons hx
  have hp' := pAct_ok he hp wk n.1
  have hok := h.bwd_ok hw hp' ht
  have hs := h.sound hw hp' ht
  rw [D.ctx_wk, ← D.ctx_nat Γ he] at hok hs
  obtain ⟨_,hr⟩ := he.real
  have hf := D.close_func a hr
  have hg := section_ok h he hp
  have hg' := (hf.allP_valid (D.valid j)).tr.act_ok wk hg
  rw [Dim.id_comp] at hg'
  rw [bwd_embed h he hp hn₀, Form.observe]
  apply Good.gen
  simp only [strategy, hf.allP_act (D.valid j) wk hg, Dim.id_comp]
  erw [hf.all_read hg' hn₀, D.body_app _ _ _ hx]
  simp only [Form.allP, Fam.pi_act, Dim.comp_id, sectionAt, hx, ↓reduceIte]
  exact Gam.good_hide (D.ctx_ok Γ he) hp hok hs

end Gen

theorem Interp.gen {D : Frame Form} [IsBase D] [IsAll D] {V : List Kind}
    {Γ : OCtx V} {m : Tm} {j : Kind} {a : Con (j :: V) .star}
    (h : Interp D (OCtx.wk Γ j) m a) : Interp D Γ m (.all j a) := by
  obtain ⟨s,h⟩ := h
  refine ⟨Gen.strategy D Γ a s, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p e r he hp
    rw [D.den_all]
    exact Fam.real_embed (Gen.section_real h he hp)
  · intro ρ p t e r q he hp ht
    rw [D.den_all] at ht
    exact Gen.bwd_real h he hp ht
  · intro ρ p u he hp
    rw [D.den_all]
    exact Gen.fwd_nat h u he hp
  · intro ρ p t u he hp ht
    rw [D.den_all] at ht ⊢
    exact Gen.bwd_nat h u he hp ht
  · intro ρ p t he hp ht
    rw [D.den_all] at ht ⊢
    exact Gen.sound h he hp ht

end
end FomegaCollapse
