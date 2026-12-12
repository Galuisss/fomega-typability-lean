import FomegaCollapse.Strategy
import FomegaCollapse.Implication

/-! The positive realizer of a lambda is a pair of tracked sections. Their
argument is tested in an arbitrary future world. Only the demands on the
outer context need to hide the fresh coordinates. -/

namespace FomegaCollapse
open Code Fam
noncomputable section
open Classical
namespace Abs

variable {V : List Kind} (D : Frame Form) (Γ : OCtx V) (a b : Con V .star)
    (s : Strategy V) (ρ : Env Form V) (p : List Point)

def pos (u : Dim) (x : Point) : Point :=
  s.fwd (D.actEnv ρ u) (x :: Gam.pAct (D.ctx Γ ρ) u p)

def neg (u : Dim) (y : Point × Point) : List Point :=
  s.bwd (D.actEnv ρ u) (y.1 :: Gam.pAct (D.ctx Γ ρ) u p) y.2

def closure : Form.ArrowPoint :=
  (fun u x => if (D.den a ρ).pos.ok u x then pos D Γ s ρ p u x else default,
   fun u y => if ((D.den a ρ).arrN (D.den b ρ)).ok u y then
     (neg D Γ s ρ p u y).headD default else default)

def posCode := cl% (fun e r u x =>
  s.up •ₐ (D.actEnvCode V •ₐ e •ₐ u)
    •ₐ pair x (Gam.pActCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ u •ₐ r))

def negCode := cl% (fun e r u y =>
  s.down •ₐ (D.actEnvCode V •ₐ e •ₐ u)
    •ₐ pair (fst •ₐ y) (Gam.pActCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ u •ₐ r)
    •ₐ (snd •ₐ y))

def strat : Strategy V where
  fwd ρ p := ((D.den a ρ).arrP (D.den b ρ)).embed Dim.id (closure D Γ a b s ρ p)
  bwd ρ p t :=
    let y := ((D.den a ρ).arrN (D.den b ρ)).unpack Dim.wk t
    Gam.hide (D.ctx Γ ρ) (neg D Γ s ρ p Dim.wk y).tail
  up := cl% (fun e r => pair (posCode D Γ s •ₐ e •ₐ r)
    (cl% (fun u z => fst •ₐ (negCode D Γ s •ₐ e •ₐ r •ₐ u •ₐ z))))
  down := cl% (fun e r q =>
    Gam.hideCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ
      (snd •ₐ (negCode D Γ s •ₐ e •ₐ r •ₐ ofDim Dim.wk •ₐ q)))

variable {D Γ a b s ρ p} [IsBase D] {m : Tm} {e r q : Code} {u : Dim}
  {x t : Point} {y : Point × Point}

theorem args_real (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (hx : (D.den a ρ).pos.real u x q) :
    Gam.pReal (D.ctx (a::Γ) (D.actEnv ρ u)) (x :: Gam.pAct (D.ctx Γ ρ) u p)
      (pair q (Gam.pActCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ ofDim u •ₐ r)) := by
  rw [← D.ctx_nat _ he.ok, Frame.ctx_cons, Gam.pull_cons]
  apply Gam.pReal.cons
  · simpa using hx
  · simpa only [Frame.ctx_length] using (D.ctx_real Γ he).pAct u hp

theorem args_ok (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hx : (D.den a ρ).pos.ok u x) :
    Gam.pOk (D.ctx (a::Γ) (D.actEnv ρ u)) (x :: Gam.pAct (D.ctx Γ ρ) u p) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  obtain ⟨_,hx⟩ := hx
  exact (args_real he hp hx).ok

theorem pos_real (h : Wins D (a::Γ) m b s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (hx : (D.den a ρ).pos.real u x q) :
    (D.den b ρ).pos.real u (pos D Γ s ρ p u x) (posCode D Γ s •ₐ e •ₐ r •ₐ ofDim u •ₐ q) := by
  have hh := h.fwd (he.act u) (args_real he hp hx)
  rw [← D.den_nat _ he.ok] at hh
  simpa [pos, posCode] using hh

theorem neg_real (h : Wins D (a::Γ) m b s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (hy : ((D.den a ρ).arrN (D.den b ρ)).real u y q) :
    Gam.nReal ((D.den a ρ).pull u :: Gam.pull (D.ctx Γ ρ) u)
      (neg D Γ s ρ p u y) (negCode D Γ s •ₐ e •ₐ r •ₐ ofDim u •ₐ q) := by
  have ht : (D.den b (D.actEnv ρ u)).neg.real Dim.id y.2 (snd •ₐ q) := by
    rw [← D.den_nat _ he.ok]
    simpa using hy.2
  have hh := h.bwd (he.act u) (args_real he hp hy.1) ht
  rw [← D.ctx_nat _ he.ok, Frame.ctx_cons, Gam.pull_cons] at hh
  simpa [neg, negCode] using hh

theorem neg_ok (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hy : ((D.den a ρ).arrN (D.den b ρ)).ok u y) :
    Gam.nOk ((D.den a ρ).pull u :: Gam.pull (D.ctx Γ ρ) u) (neg D Γ s ρ p u y) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  obtain ⟨_,hy⟩ := hy
  exact (neg_real h he hp hy).ok

theorem pos_nat (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) (v : Dim)
    (hx : (D.den a ρ).pos.ok u x) :
    (D.den b ρ).pos.act u v (pos D Γ s ρ p u x) =
      pos D Γ s ρ p (u ≫ᵈ v) ((D.den a ρ).pos.act u v x) := by
  have hh := h.fwd_nat v (he.act u) (args_ok he hp hx)
  rw [← D.den_nat _ he, ← D.ctx_nat _ he, Frame.ctx_cons, Gam.pull_cons,
    Gam.pAct, Gam.pAct_comp (D.ctx_ok _ he) _ _ hp, he.act_comp] at hh
  simpa [pos] using hh

theorem neg_nat (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) (v : Dim)
    (hy : ((D.den a ρ).arrN (D.den b ρ)).ok u y) :
    Gam.nAct ((D.den a ρ).pull u :: Gam.pull (D.ctx Γ ρ) u) v (neg D Γ s ρ p u y) =
      neg D Γ s ρ p (u ≫ᵈ v) (((D.den a ρ).arrN (D.den b ρ)).act u v y) := by
  rw [Form.arrN, prod_ok] at hy
  have ht : (D.den b (D.actEnv ρ u)).neg.ok Dim.id y.2 := by
    rw [← D.den_nat _ he]
    simpa using hy.2
  have hh := h.bwd_nat v (he.act u) (args_ok he hp hy.1) ht
  rw [← D.den_nat _ he, ← D.ctx_nat _ he, Frame.ctx_cons, Gam.pull_cons,
    Gam.pAct, Gam.pAct_comp (D.ctx_ok _ he) _ _ hp, he.act_comp] at hh
  simpa [neg, Form.arrN, Fam.prod] using hh

theorem closure_real (h : Wins D (a::Γ) m b s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r) :
    ((D.den a ρ).arrP (D.den b ρ)).real Dim.id (closure D Γ a b s ρ p)
      ((strat D Γ a b s).up •ₐ e •ₐ r) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro v z q hz
      rw [Dim.id_comp] at hz
      simp only [closure, ite_eq_left (show (D.den a ρ).pos.ok v z from ⟨_,hz⟩),
        Dim.id_comp, pull_real, Dim.comp_id, strat, mk_app, fst_pair, B_app, S_app, C_app, I_app]
      exact pos_real h he hp hz
    · intro v w z hz
      rw [Dim.id_comp] at hz
      have hv := (D.den_real a he).pos.tr.act_ok w hz
      simp only [closure, Dim.id_comp, pull_act, Dim.comp_id, ite_eq_left hz, ite_eq_left hv]
      exact pos_nat h he.ok hp.ok w hz
    · intro v z hz
      rw [Dim.id_comp] at hz
      exact ite_eq_right hz
  · refine ⟨?_, ?_, ?_⟩
    · intro v z q hz
      rw [Dim.id_comp] at hz
      have hh := neg_real h he hp hz
      simp only [closure, ite_eq_left (show ((D.den a ρ).arrN (D.den b ρ)).ok v z from ⟨_,hz⟩),
        Dim.id_comp, pull_real, Dim.comp_id, strat, mk_app, snd_pair, B_app, S_app, C_app, I_app]
      generalize neg D Γ s ρ p v z = ys at *
      cases ys with
      | nil => contradiction
      | cons y ys => simpa using hh.1
    · intro v w z hz
      rw [Dim.id_comp] at hz
      change ((D.den a ρ).arrN (D.den b ρ)).ok v z at hz
      have hv := ((D.den_real a he).arrN (D.den_real b he)).tr.act_ok w hz
      simp only [closure, Dim.id_comp, pull_act, Dim.comp_id]
      erw [ite_eq_left hz, ite_eq_left hv]
      change _ = (neg D Γ s ρ p (v ≫ᵈ w)
        (((D.den a ρ).arrN (D.den b ρ)).act v w z)).headD default
      rw [← neg_nat h he.ok hp.ok w hz]
      have hn := neg_ok h he.ok hp.ok hz
      cases eq : neg D Γ s ρ p v z with
      | nil => rw [eq] at hn; simp at hn
      | cons y ys => simp [Gam.nAct]
    · intro v z hz
      rw [Dim.id_comp] at hz
      exact ite_eq_right hz

theorem closure_ok (h : Wins D (a::Γ) m b s) (he : D.EnvOk ρ)
    (hp : Gam.pOk (D.ctx Γ ρ) p) :
    ((D.den a ρ).arrP (D.den b ρ)).ok Dim.id (closure D Γ a b s ρ p) := by
  obtain ⟨_,he⟩ := he.real
  obtain ⟨_,hp⟩ := hp
  exact ⟨_,closure_real h he hp⟩

theorem neg_shift (s : Strategy V) (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (u v : Dim) (z : Point × Point) :
    neg D Γ s (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p) v z =
    neg D Γ s ρ p (u ≫ᵈ v) z := by
  rw [neg, neg, he.act_comp, ← D.ctx_nat _ he, Gam.pAct_comp (D.ctx_ok _ he) _ _ hp]

theorem closure_shift (a b : Con V .star) (s : Strategy V) (he : D.EnvOk ρ)
    (hp : Gam.pOk (D.ctx Γ ρ) p) (u : Dim) :
    closure D Γ a b s (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p) =
      ((D.den a ρ).arrP (D.den b ρ)).act Dim.id u (closure D Γ a b s ρ p) := by
  rw [Form.arrP_act]
  apply Prod.ext
  · funext v z
    simp only [closure, pos, ← D.den_nat _ he, ← D.ctx_nat _ he, he.act_comp, Form.pull_pos,
      pull_ok, Gam.pAct_comp (D.ctx_ok _ he) _ _ hp]
  · funext v z
    simp only [closure, ← D.den_nat _ he, Form.pull_arrN, pull_ok, neg_shift s he hp]

theorem forward (h : Wins D (a::Γ) m b s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r) :
    ((D.den a ρ).arr (D.den b ρ)).pos.real Dim.id ((strat D Γ a b s).fwd ρ p)
      ((strat D Γ a b s).up •ₐ e •ₐ r) :=
  real_embed (closure_real h he hp)

theorem forward_nat (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) (u : Dim) :
    ((D.den a ρ).arr (D.den b ρ)).pos.act Dim.id u ((strat D Γ a b s).fwd ρ p) =
      (strat D Γ a b s).fwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p) := by
  obtain ⟨_,hr⟩ := he.real
  have hf := closure_ok h he hp
  have hl := ((D.den_real a hr).arrP (D.den_real b hr)).act_embed u hf
  simp only [strat, ← D.den_nat _ he, Form.pull_arrP, embed_pull, Dim.comp_id, Form.arr,
    closure_shift a b s he hp]
  simpa only [Dim.id_comp] using hl

theorem backward (h : Wins D (a::Γ) m b s)
    (he : D.EnvReal ρ e) (hp : Gam.pReal (D.ctx Γ ρ) p r)
    (ht : ((D.den a ρ).arr (D.den b ρ)).neg.real Dim.id t q) :
    Gam.nReal (D.ctx Γ ρ) ((strat D Γ a b s).bwd ρ p t)
      ((strat D Γ a b s).down •ₐ e •ₐ r •ₐ q) := by
  change ((D.den a ρ).arrN (D.den b ρ)).pack.real (Dim.id ≫ᵈ Dim.wk) t q at ht
  rw [Dim.id_comp] at ht
  have hn := neg_real h he hp (((D.den_real a he).arrNM (D.den_real b he)).unpack_real ht)
  simp only [strat, B_app, C_app, S_app, I_app]
  rw [← D.ctx_length Γ ρ]
  apply (D.ctx_real Γ he).hide
  cases eq : neg D Γ s ρ p Dim.wk (((D.den a ρ).arrN (D.den b ρ)).unpack Dim.wk t) with
  | nil => rw [eq] at hn; contradiction
  | cons y n => rw [eq] at hn; exact hn.2

theorem unpack_wk {A B : Form}
    (ht : (A.arr B).neg.ok Dim.id t) :
    (A.arrN B).ok Dim.wk ((A.arrN B).unpack Dim.wk t) := by
  change (A.arrN B).pack.ok (Dim.id ≫ᵈ Dim.wk) t at ht
  rw [Dim.id_comp] at ht
  exact (A.arrN B).unpack_ok ht

theorem unpack_wk_act {A B : Form} {c d : Code} (ha : A.Real c) (hb : B.Real d)
    (ht : (A.arr B).neg.ok Dim.id t) (u : Dim) :
    ((A.pull u).arrN (B.pull u)).unpack Dim.wk ((A.arr B).neg.act Dim.id u t) =
    (A.arrN B).act Dim.wk (Dim.lift u) ((A.arrN B).unpack Dim.wk t) := by
  change (A.arrN B).pack.ok (Dim.id ≫ᵈ Dim.wk) t at ht
  rw [Dim.id_comp] at ht
  obtain ⟨_,z,hz,rfl⟩ := ht
  rw [Form.pull_arrN, Fam.unpack_pull]
  change (A.arrN B).unpack (u ≫ᵈ Dim.wk)
    ((A.arrN B).pack.act (Dim.id ≫ᵈ Dim.wk) (Dim.lift u) ((A.arrN B).embed Dim.wk z)) = _
  rw [Dim.id_comp, (ha.arrN hb).act_embed _ ⟨_,hz⟩, ← Dim.wk_lift,
      (ha.arrNM hb).unpack_embed ((ha.arrN hb).tr.act_ok _ ⟨_,hz⟩),
      (ha.arrNM hb).unpack_embed ⟨_,hz⟩]

theorem backward_nat (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p) (u : Dim)
    (ht : ((D.den a ρ).arr (D.den b ρ)).neg.ok Dim.id t) :
    Gam.nAct (D.ctx Γ ρ) u ((strat D Γ a b s).bwd ρ p t) =
      (strat D Γ a b s).bwd (D.actEnv ρ u) (Gam.pAct (D.ctx Γ ρ) u p)
        (((D.den a ρ).arr (D.den b ρ)).neg.act Dim.id u t) := by
  obtain ⟨_,hr⟩ := he.real
  have ha := D.den_real a hr
  have hb := D.den_real b hr
  have hy := unpack_wk ht
  have hn := neg_ok h he hp hy
  let d := neg D Γ s ρ p Dim.wk (((D.den a ρ).arrN (D.den b ρ)).unpack Dim.wk t)
  have htl : Gam.nOk (Gam.pull (D.ctx Γ ρ) Dim.wk) d.tail := by
    change Gam.nOk (_::_) d at hn
    cases hd : d with
    | nil => rw [hd] at hn; simp at hn
    | cons _ _ => rw [hd] at hn; exact (Gam.nOk_cons.mp hn).2
  simp only [strat, ← D.ctx_nat _ he, ← D.den_nat _ he, unpack_wk_act ha hb ht,
    neg_shift s he hp, ← Dim.wk_lift, ← neg_nat h he hp _ hy]
  rw [Gam.hide_act (D.ctx_ok Γ he) _ htl]
  congr 1
  change Gam.nAct _ _ d.tail = (Gam.nAct _ _ d).tail
  change Gam.nOk (_::_) d at hn
  cases hd : d with
  | nil => rw [hd] at hn; simp at hn
  | cons => rfl

theorem sound_body (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (hy : ((D.den a ρ).arrN (D.den b ρ)).ok Dim.wk y) :
    Good
      (Gam.view (Gam.pull (D.ctx Γ ρ) Dim.wk) (Gam.pAct (D.ctx Γ ρ) Dim.wk p)
        (neg D Γ s ρ p Dim.wk y).tail)
      (.lam m)
      (.arr ((D.den a ρ).observe Dim.wk y.1 ((neg D Γ s ρ p Dim.wk y).headD default))
        ((D.den b ρ).observe Dim.wk (pos D Γ s ρ p Dim.wk y.1) y.2)) := by
  have hn := neg_ok h he hp hy
  rw [Form.arrN, prod_ok] at hy
  have ht : (D.den b (D.actEnv ρ Dim.wk)).neg.ok Dim.id y.2 := by
    rw [← D.den_nat _ he]
    simpa using hy.2
  have hbody := h.sound (he.act Dim.wk) (args_ok he hp hy.1) ht
  rw [← D.ctx_nat _ he, ← D.den_nat _ he, Frame.ctx_cons, Gam.pull_cons] at hbody
  change Good (Gam.view _ _ (neg D Γ s ρ p Dim.wk y)) _ _ at hbody
  cases hd : neg D Γ s ρ p Dim.wk y with
  | nil => rw [hd] at hn; simp at hn
  | cons d ds =>
    rw [hd] at hbody
    apply Good.lam
    simpa [Gam.view, Form.pull_observe, Dim.comp_id, pos] using hbody

theorem sound (h : Wins D (a::Γ) m b s)
    (he : D.EnvOk ρ) (hp : Gam.pOk (D.ctx Γ ρ) p)
    (ht : ((D.den a ρ).arr (D.den b ρ)).neg.ok Dim.id t) :
    Good (Gam.view (D.ctx Γ ρ) p ((strat D Γ a b s).bwd ρ p t)) (.lam m)
      (((D.den a ρ).arr (D.den b ρ)).observe Dim.id ((strat D Γ a b s).fwd ρ p) t) := by
  obtain ⟨_,hr⟩ := he.real
  have ha := D.den_real a hr
  have hb := D.den_real b hr
  have hf := closure_ok h he hp
  change ((D.den a ρ).arrN (D.den b ρ)).pack.ok (Dim.id ≫ᵈ Dim.wk) t at ht
  rw [Dim.id_comp] at ht
  obtain ⟨_,⟨x,y⟩,hxy,rfl⟩ := ht
  have hy : ((D.den a ρ).arrN (D.den b ρ)).ok Dim.wk (x,y) := ⟨_,hxy⟩
  have hx := (prod_ok _ _ _ _).mp (show ((D.den a ρ).pos.prod (D.den b ρ).neg).ok
    Dim.wk (x,y) from hy)
  have hf' := (ha.arrP hb).tr.act_ok Dim.wk hf
  rw [Dim.id_comp] at hf'
  have hn := neg_ok h he hp hy
  have htl : Gam.nOk (Gam.pull (D.ctx Γ ρ) Dim.wk) (neg D Γ s ρ p Dim.wk (x,y)).tail := by
    cases hd : neg D Γ s ρ p Dim.wk (x,y) with
    | nil => rw [hd] at hn; simp at hn
    | cons _ _ => rw [hd] at hn; exact (Gam.nOk_cons.mp hn).2
  have hi := Gam.good_hide (D.ctx_ok _ he) hp htl (sound_body h he hp hy)
  simp only [strat, Form.observe, (ha.arrNM hb).unpack_embed hy]
  rw [ha.arrP_act hb Dim.wk hf, Dim.id_comp]
  rw [Form.arrP_act] at hf'
  rw [ha.arr_read hb hf' hy]
  apply Good.gen
  simpa only [Form.arrP_act, closure, Dim.comp_id, ite_eq_left hy,
    ite_eq_left (show (D.den a ρ).pos.ok Dim.wk x from hx.1)] using hi

end Abs

theorem Interp.lam {D : Frame Form} [IsBase D] [IsArr D] {V Γ m} {a b : Con V .star}
    (h : Interp D (a::Γ) m b) : Interp D Γ (.lam m) (.arr a b) := by
  obtain ⟨s,h⟩ := h
  refine ⟨Abs.strat D Γ a b s, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p e r he hp
    rw [Frame.den_arr]
    exact Abs.forward h he hp
  · intro ρ p t e r q he hp ht
    rw [Frame.den_arr] at ht
    exact Abs.backward h he hp ht
  · intro ρ p u he hp
    rw [Frame.den_arr]
    exact Abs.forward_nat h he hp u
  · intro ρ p t u he hp ht
    rw [Frame.den_arr] at ht ⊢
    exact Abs.backward_nat h he hp u ht
  · intro ρ p t he hp ht
    rw [Frame.den_arr] at ht ⊢
    exact Abs.sound h he hp ht

end
end FomegaCollapse
