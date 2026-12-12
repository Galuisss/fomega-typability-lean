import FomegaCollapse.Product

namespace FomegaCollapse.Fam
open Code

variable {X Y : Type} {A : Fam X} {B : Dim → X → Fam Y} {a b : Code}
def sigma (A : Fam X) (B : Dim → X → Fam Y) : Fam (X × Y) where
  real u x p := A.real u x.1 (fst •ₐ p) ∧ (B u x.1).real Dim.id x.2 (snd •ₐ p)
  pt u := (A.pt u, (B u (A.pt u)).pt Dim.id)
  act u v x := (A.act u v x.1, (B u x.1).act Dim.id v x.2)
  glue u c x y :=
    let z := A.glue u c x.1 y.1
    (z, (B u z).glue Dim.id c x.2 y.2)

theorem pull_sigma (A : Fam X) (B : Dim → X → Fam Y) (u : Dim) :
    (A.sigma B).pull u = (A.pull u).sigma (fun v x => B (u ≫ᵈ v) x) := rfl

theorem sigma_real {u : Dim} {x : X} {y : Y} {p q : Code}
    (hx : A.real u x p) (hy : (B u x).real Dim.id y q) :
    (A.sigma B).real u (x,y) (pair p q) := by simpa [sigma] using And.intro hx hy

@[simp] theorem sigma_ok (A : Fam X) (B : Dim → X → Fam Y) (u : Dim) (x : X × Y) :
    (A.sigma B).ok u x ↔ A.ok u x.1 ∧ (B u x.1).ok Dim.id x.2 := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨_,h⟩,⟨_,g⟩⟩
    exact ⟨_,sigma_real h g⟩

theorem Dep.laws (hb : A.Dep B b) {u : Dim} {x : X} (hx : A.ok u x) : (B u x).Laws := by
  obtain ⟨_,h⟩ := hx
  exact (hb.valid h).laws

theorem Dep.face (hb : A.Dep B b) (ha : A.Valid a) (u : Dim) (c : Nat)
    (i : Bool) {x y : X} (hx : A.ok (u ≫ᵈ Dim.face c false) x)
    (hy : A.ok (u ≫ᵈ Dim.face c true) y) :
    B (u ≫ᵈ Dim.face c i) (if i then y else x) =
      (B u (A.glue u c x y)).pull (Dim.face c i) := by
  rw [← ha.laws.face u c i hx hy, hb.nat _ (ha.tr.glue_ok u c hx hy)]

theorem Valid.sigmaLaws (ha : A.Valid a) (hb : A.Dep B b) : (A.sigma B).Laws where
  id := by
    intro u x hx
    rw [sigma_ok] at hx
    exact Prod.ext (ha.laws.id hx.1) ((hb.laws hx.1).id hx.2)
  comp := by
    intro u v w x hx
    rw [sigma_ok] at hx
    apply Prod.ext (ha.laws.comp v w hx.1)
    change (B (u ≫ᵈ v) (A.act u v x.1)).act Dim.id w ((B u x.1).act Dim.id v x.2) = _
    rw [hb.nat v hx.1, pull_act, Dim.comp_id]
    simpa [Fam.sigma] using (hb.laws hx.1).comp v w hx.2
  pt := by
    intro u v
    apply Prod.ext (ha.laws.pt u v)
    change (B u (A.pt u)).act Dim.id v ((B u (A.pt u)).pt Dim.id) =
      (B (u ≫ᵈ v) (A.pt (u ≫ᵈ v))).pt Dim.id
    rw [← ha.laws.pt u v, hb.nat v (ha.tr.pt_ok u), pull_pt, Dim.comp_id,
      (hb.laws (ha.tr.pt_ok u)).pt, Dim.id_comp]
  face := by
    intro u c i x y hx hy
    rw [sigma_ok] at hx hy
    have h₀ := hx.2
    have h₁ := hy.2
    rw [show B _ x.1 = _ from hb.face ha u c false hx.1 hy.1] at h₀
    rw [show B _ y.1 = _ from hb.face ha u c true hx.1 hy.1] at h₁
    have hl := hb.laws (ha.tr.glue_ok u c hx.1 hy.1)
    have h := hl.face Dim.id c i (x := x.2) (y := y.2)
      (by simpa using h₀) (by simpa using h₁)
    cases i <;> exact Prod.ext (ha.laws.face u c _ hx.1 hy.1) h
  glue := by
    intro u v c d e x y hx hy
    rw [sigma_ok] at hx hy
    apply Prod.ext (ha.laws.glue u v c d e hx.1 hy.1)
    have h₀ := hx.2
    have h₁ := hy.2
    have e₀ := hb.face ha u c false hx.1 hy.1
    have e₁ := hb.face ha u c true hx.1 hy.1
    simp only [Bool.false_eq_true, _root_.ite_false, _root_.ite_true] at e₀ e₁
    rw [e₀] at h₀
    rw [e₁] at h₁
    have hl := hb.laws (ha.tr.glue_ok u c hx.1 hy.1)
    have h := hl.glue Dim.id v c d e (x := x.2) (y := y.2)
      (by simpa using h₀) (by simpa using h₁)
    simp only [Dim.id_comp] at h
    simp only [Fam.sigma, ←ha.laws.glue u v c d e hx.1 hy.1, e₀, e₁,
      hb.nat v (ha.tr.glue_ok u c hx.1 hy.1), pull_glue, pull_act, Dim.comp_id]
    exact h


def sigmaPt := cl% (fun a b u =>
  let p := fst •ₐ a •ₐ u
  pair p (fst •ₐ (b •ₐ u •ₐ p) •ₐ ofDim Dim.id))

def sigmaAct := cl% (fun a b u v p =>
  pair (fst •ₐ (snd •ₐ a) •ₐ u •ₐ v •ₐ (fst •ₐ p))
    (fst •ₐ (snd •ₐ (b •ₐ u •ₐ (fst •ₐ p))) •ₐ ofDim Dim.id •ₐ v •ₐ (snd •ₐ p)))

def sigmaGlue := cl% (fun a b u c p q =>
  let k := snd •ₐ (snd •ₐ a) •ₐ u •ₐ c •ₐ (fst •ₐ p) •ₐ (fst •ₐ q)
  pair k (snd •ₐ (snd •ₐ (b •ₐ u •ₐ k)) •ₐ ofDim Dim.id •ₐ c •ₐ (snd •ₐ p) •ₐ (snd •ₐ q)))

def sigmaCode := cl% (fun a b =>
  pair (sigmaPt •ₐ a •ₐ b) (pair (sigmaAct •ₐ a •ₐ b) (sigmaGlue •ₐ a •ₐ b)))

theorem Valid.sigma (ha : A.Valid a) (hb : A.Dep B b) : (A.sigma B).Valid (sigmaCode •ₐ a •ₐ b) := by
  refine ⟨ha.sigmaLaws hb, ?_, ?_, ?_⟩
  · intro u
    have h := (hb.valid (ha.tr.pt u)).tr.pt Dim.id
    simp only [Fam.sigma, baseCode, sigmaCode, sigmaPt, Code.S_app, Code.B_app,
      Code.C_app, Code.I_app, Code.mk_app, Code.fst_pair, Code.snd_pair]
    exact ⟨ha.tr.pt u,h⟩
  · intro u v x p hx
    have h := (hb.valid hx.1).tr.act v hx.2
    simp [Fam.sigma,sigmaCode,sigmaAct,actCode, hb.nat v (x := x.1) (u := u) ⟨_,hx.1⟩]
    rw [Dim.id_comp] at h
    exact ⟨ha.tr.act v hx.1,h⟩
  · intro u c x y p q hx hy
    have h := ha.tr.glue u c hx.1 hy.1
    have e₀ := hb.face ha u c false (x:=x.1) (y:=y.1) ⟨_,hx.1⟩ ⟨_,hy.1⟩
    have e₁ := hb.face ha u c true (x:=x.1) (y:=y.1) ⟨_,hx.1⟩ ⟨_,hy.1⟩
    have rx := hx.2
    have ry := hy.2
    simp only [Bool.false_eq_true, _root_.ite_false, _root_.ite_true] at e₀ e₁
    rw [e₀] at rx
    rw [e₁] at ry
    have e := (hb.valid h).tr.glue Dim.id c (x:=x.2) (y:=y.2) (p:=snd •ₐ p) (q:=snd •ₐ q)
      (by simpa using rx) (by simpa using ry)
    simp [Fam.sigma, sigmaCode, sigmaGlue, glueCode]
    exact ⟨h,e⟩
end FomegaCollapse.Fam
