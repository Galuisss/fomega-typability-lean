import FomegaCollapse.Strategy
import FomegaCollapse.Implication

/-! Evaluation of strategies. The function receives the positive argument
and the final challenge. Its backward component challenges the argument. -/

namespace FomegaCollapse
open Code
noncomputable section

namespace Form

def apFwd (A B : Form) (f x : Point) : Point :=
  ((A.arrP B).unpack Dim.id f).1 Dim.id x

def apArg (A B : Form) (f x t : Point) : Point :=
  ((A.arrP B).unpack Dim.id f).2 Dim.id (x,t)

def apTest (A B : Form) (x t : Point) : Point :=
  (A.arr B).core.raiseN Dim.id ((A.arrN B).embed Dim.id (x,t))

variable {A B : Form} {a b r s q : Code} {f x t : Point}

theorem Real.apFwd_real (ha : A.Real a) (hb : B.Real b)
    (hf : (A.arr B).pos.real Dim.id f r) (hx : A.pos.real Dim.id x s) :
    B.pos.real Dim.id (A.apFwd B f x) (fst •ₐ r •ₐ ofDim Dim.id •ₐ s) :=
  Fam.hom_eval ((ha.arrPM hb).unpack_real hf).1 hx

theorem Real.apArg_real (ha : A.Real a) (hb : B.Real b)
    (hf : (A.arr B).pos.real Dim.id f r) (hx : A.pos.real Dim.id x s)
    (ht : B.neg.real Dim.id t q) :
    A.neg.real Dim.id (A.apArg B f x t) (snd •ₐ r •ₐ ofDim Dim.id •ₐ pair s q) :=
  Fam.hom_eval ((ha.arrPM hb).unpack_real hf).2 (Fam.prod_real hx ht)

theorem Real.apTest_real (ha : A.Real a) (hb : B.Real b)
    (hx : A.pos.real Dim.id x s) (ht : B.neg.real Dim.id t q) :
    (A.arr B).neg.real Dim.id (A.apTest B x t)
      (Fam.raiseNCode •ₐ (arrNCode •ₐ a •ₐ b) •ₐ ofDim Dim.id •ₐ pair s q) :=
  (ha.arrN hb).pack.raiseN_real (Fam.real_embed (Fam.prod_real hx ht))

theorem Real.apArg_ok (ha : A.Real a) (hb : B.Real b)
    (hf : (A.arr B).pos.ok Dim.id f) (hx : A.pos.ok Dim.id x) (ht : B.neg.ok Dim.id t) :
    A.neg.ok Dim.id (A.apArg B f x t) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,ht⟩ := ht
  exact ⟨_,ha.apArg_real hb hf hx ht⟩

theorem Real.apTest_ok (ha : A.Real a) (hb : B.Real b)
    (hx : A.pos.ok Dim.id x) (ht : B.neg.ok Dim.id t) :
    (A.arr B).neg.ok Dim.id (A.apTest B x t) := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,ht⟩ := ht
  exact ⟨_,ha.apTest_real hb hx ht⟩

private theorem unpackAct (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hf : (A.arr B).pos.ok Dim.id f) :
    (arrP (A.pull v) (B.pull v)).unpack Dim.id ((A.arr B).pos.act Dim.id v f) =
    (A.arrP B).act Dim.id v ((A.arrP B).unpack Dim.id f) := by
  rw [pull_arrP,Fam.unpack_pull]
  change (A.arrP B).unpack (v ≫ᵈ Dim.id)
    ((A.arrP B).embed (Dim.id ≫ᵈ v)
      ((A.arrP B).act Dim.id v ((A.arrP B).unpack Dim.id f))) = _
  simpa only [Dim.comp_id, Dim.id_comp] using (ha.arrPM hb).unpack_embed
    ((ha.arrP hb).tr.act_ok v ((A.arrP B).unpack_ok hf))

theorem Real.apFwd_nat (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hf : (A.arr B).pos.ok Dim.id f) (hx : A.pos.ok Dim.id x) :
    B.pos.act Dim.id v (A.apFwd B f x) = (A.pull v).apFwd (B.pull v)
      ((A.arr B).pos.act Dim.id v f) (A.pos.act Dim.id v x) := by
  have h := (A.arrP B).unpack_ok hf
  rw [Form.arrP, Fam.prod_ok] at h
  rw [apFwd, apFwd, unpackAct ha hb v hf, Form.arrP_act]
  simp only [Dim.comp_id]
  exact Fam.hom_nat v h.1 hx

theorem Real.apArg_nat (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hf : (A.arr B).pos.ok Dim.id f) (hx : A.pos.ok Dim.id x) (ht : B.neg.ok Dim.id t) :
    A.neg.act Dim.id v (A.apArg B f x t) = (A.pull v).apArg (B.pull v)
      ((A.arr B).pos.act Dim.id v f) (A.pos.act Dim.id v x) (B.neg.act Dim.id v t) := by
  have h := (A.arrP B).unpack_ok hf
  rw [Form.arrP, Fam.prod_ok] at h
  have he : (A.pos.prod B.neg).ok Dim.id (x,t) := (Fam.prod_ok ..).mpr ⟨hx,ht⟩
  rw [apArg, apArg, unpackAct ha hb v hf, Form.arrP_act]
  simp only [Dim.comp_id]
  exact Fam.hom_nat v h.2 he

theorem Real.apTest_nat (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hx : A.pos.ok Dim.id x) (ht : B.neg.ok Dim.id t) :
    (A.arr B).neg.act Dim.id v (A.apTest B x t) = (A.pull v).apTest (B.pull v)
      (A.pos.act Dim.id v x) (B.neg.act Dim.id v t) := by
  have he : (A.arrN B).ok Dim.id (x,t) := (Fam.prod_ok ..).mpr ⟨hx,ht⟩
  simp only [apTest, Form.neg, (ha.arr hb).core.raiseN_act v (Fam.ok_embed he),
    ha.arrN_act hb v he, ← pull_arr, pull_core, Fam.raiseN_pull, pull_arrN,
    Fam.embed_pull, Dim.comp_id, Dim.id_comp]

theorem Real.ap_good (ha : A.Real a) (hb : B.Real b)
    (hf : (A.arr B).pos.ok Dim.id f) (hx : A.pos.ok Dim.id x) (ht : B.neg.ok Dim.id t)
    {G : List Tree} {m : Tm}
    (h : Good G m ((A.arr B).observe Dim.id f (A.apTest B x t))) :
    Good G m (.arr (A.observe Dim.id x (A.apArg B f x t))
      (B.observe Dim.id (A.apFwd B f x) t)) := by
  have he : (A.arrN B).ok Dim.id (x,t) := (Fam.prod_ok ..).mpr ⟨hx,ht⟩
  have hg := (ha.arr hb).good_raise hf (Fam.ok_embed he) h
  simp only [Form.arr,(ha.arrNM hb).unpack_embed he,arrRead] at hg
  exact hg

end Form

variable {V : List Kind} {Γ : OCtx V} {m n : Tm} {a b : Con V .star}
  {D : Frame Form} [IsBase D] [IsArr D]

private def appStrategy (D : Frame Form) (Γ : OCtx V) (a b : Con V .star)
    (f g : Strategy V) : Strategy V where
  fwd ρ p := (D.den a ρ).apFwd (D.den b ρ) (f.fwd ρ p) (g.fwd ρ p)
  bwd ρ p t := Gam.join (D.ctx Γ ρ)
    (f.bwd ρ p ((D.den a ρ).apTest (D.den b ρ) (g.fwd ρ p) t))
    (g.bwd ρ p ((D.den a ρ).apArg (D.den b ρ) (f.fwd ρ p) (g.fwd ρ p) t))
  up := cl% (fun e p => fst •ₐ (f.up •ₐ e •ₐ p) •ₐ ofDim Dim.id •ₐ (g.up •ₐ e •ₐ p))
  down := cl% (fun e p t =>
    let x := g.up •ₐ e •ₐ p
    let arg := snd •ₐ (f.up •ₐ e •ₐ p) •ₐ ofDim Dim.id •ₐ pair x t
    let test := Fam.raiseNCode •ₐ (Form.arrNCode •ₐ (D.evalCode a •ₐ e) •ₐ (D.evalCode b •ₐ e))
      •ₐ ofDim Dim.id •ₐ pair x t
    Gam.joinCode Γ.length •ₐ (D.ctxCode Γ •ₐ e) •ₐ (f.down •ₐ e •ₐ p •ₐ test)
      •ₐ (g.down •ₐ e •ₐ p •ₐ arg))

theorem Interp.ap (h : Interp D Γ m (.arr a b)) (g : Interp D Γ n a) :
    Interp D Γ (.ap m n) b := by
  obtain ⟨s,h⟩ := h
  obtain ⟨r,g⟩ := g
  refine ⟨appStrategy D Γ a b s r, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ p e q he hp
    have hs := h.fwd he hp
    rw [D.den_arr] at hs
    simpa [appStrategy] using (D.den_real a he).apFwd_real (D.den_real b he) hs (g.fwd he hp)
  · intro ρ p t e q w he hp ht
    have ha := D.den_real a he
    have hb := D.den_real b he
    have hs := h.fwd he hp
    rw [D.den_arr] at hs
    have hn := ha.apTest_real hb (g.fwd he hp) ht
    have hr := ha.apArg_real hb hs (g.fwd he hp) ht
    rw [← D.den_arr] at hn
    have hj := (D.ctx_real Γ he).join (h.bwd he hp hn) (g.bwd he hp hr)
    simpa [appStrategy] using hj
  · intro ρ p u he hp
    obtain ⟨_,ha⟩ := D.den_ok a he
    obtain ⟨_,hb⟩ := D.den_ok b he
    have hs := h.fwd_ok he hp
    have ea := h.fwd_nat u he hp
    rw [D.den_arr] at hs ea
    dsimp only [appStrategy]
    rw [ha.apFwd_nat hb u hs (g.fwd_ok he hp), D.den_nat a he u, D.den_nat b he u, ea,
        g.fwd_nat u he hp]
  · intro ρ p t u he hp ht
    obtain ⟨_,ha⟩ := D.den_ok a he
    obtain ⟨_,hb⟩ := D.den_ok b he
    have hs := h.fwd_ok he hp
    have ea := h.fwd_nat u he hp
    rw [D.den_arr] at hs ea
    have hr := g.fwd_ok he hp
    have hn := ha.apTest_ok hb hr ht
    have hw := ha.apArg_ok hb hs hr ht
    rw [← D.den_arr] at hn
    have ez := h.bwd_nat u he hp hn
    rw [D.den_arr] at ez
    dsimp only [appStrategy]
    rw [Gam.join_act (D.ctx_ok Γ he) u (h.bwd_ok he hp hn) (g.bwd_ok he hp hw),
        D.ctx_nat Γ he, ez, g.bwd_nat u he hp hw, ha.apTest_nat hb u hr ht,
        ha.apArg_nat hb u hs hr ht, D.den_nat a he, D.den_nat b he, ea,
        g.fwd_nat u he hp]
  · intro ρ p t he hp ht
    obtain ⟨_,ha⟩ := D.den_ok a he
    obtain ⟨_,hb⟩ := D.den_ok b he
    have hs := h.fwd_ok he hp
    rw [D.den_arr] at hs
    have hr := g.fwd_ok he hp
    have hn := ha.apTest_ok hb hr ht
    have hw := ha.apArg_ok hb hs hr ht
    rw [← D.den_arr] at hn
    have hj := h.bwd_ok he hp hn
    have hk := g.bwd_ok he hp hw
    have hg := h.sound he hp hn
    rw [D.den_arr] at hg
    exact Good.ap (Gam.good_join (D.ctx_ok Γ he) false hp hj hk (ha.ap_good hb hs hr ht hg))
      (Gam.good_join (D.ctx_ok Γ he) true hp hj hk (g.sound he hp hw))

end
end FomegaCollapse
