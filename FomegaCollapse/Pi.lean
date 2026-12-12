import FomegaCollapse.FamTools

/-! Tracked dependent sections. Invalid arguments receive a fixed value, so
equality on valid arguments implies equality of sections as functions. -/

namespace FomegaCollapse.Fam
open Code
noncomputable section
open Classical

private def sectionBase : Code :=
  cl% (fun b u v x => fst •ₐ (b •ₐ (dimComp •ₐ u •ₐ v) •ₐ x) •ₐ ofDim Dim.id)

private def sectionAct : Code :=
  cl% (fun _u v f w x => f •ₐ (dimComp •ₐ v •ₐ w) •ₐ x)

private def sectionFace : Code :=
  cl% (fun a u x d i =>
    fst •ₐ (snd •ₐ a) •ₐ u •ₐ (dimFace •ₐ d •ₐ i) •ₐ x)

private def sectionMix : Code :=
  cl% (fun a b u c f g v x d =>
    let w := dimComp •ₐ u •ₐ v
    let cut := dimCut •ₐ v •ₐ c •ₐ d
    let arg := sectionFace •ₐ a •ₐ w •ₐ x •ₐ d
    snd •ₐ (snd •ₐ (b •ₐ w •ₐ x)) •ₐ ofDim Dim.id •ₐ d
      •ₐ (f •ₐ cut •ₐ (arg •ₐ ofBit false))
      •ₐ (g •ₐ cut •ₐ (arg •ₐ ofBit true)))

private def sectionEnd : Code :=
  cl% (fun c f g v x i =>
    Code.ite •ₐ i •ₐ f •ₐ g •ₐ (dimComp •ₐ (dimIns •ₐ c) •ₐ v) •ₐ x)

private def sectionGlue : Code :=
  cl% (fun a b u c f g v x =>
    dimCase •ₐ v •ₐ c
      •ₐ (sectionEnd •ₐ c •ₐ f •ₐ g •ₐ v •ₐ x)
      •ₐ (sectionMix •ₐ a •ₐ b •ₐ u •ₐ c •ₐ f •ₐ g •ₐ v •ₐ x))

def piCode : Code :=
  cl% (fun a b => pair (sectionBase •ₐ b) (pair sectionAct (sectionGlue •ₐ a •ₐ b)))

theorem piCode_pt (a b : Code) (u v : Dim) (x : Code) :
    baseCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofDim v •ₐ x =
      baseCode (b •ₐ ofDim (u ≫ᵈ v) •ₐ x) •ₐ ofDim Dim.id := by
  simp [baseCode, piCode, sectionBase]

theorem piCode_act (a b : Code) (u v : Dim) (f : Code) (w : Dim) (x : Code) :
    actCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofDim v •ₐ f •ₐ ofDim w •ₐ x =
      f •ₐ ofDim (v ≫ᵈ w) •ₐ x := by
  simp [actCode, piCode, sectionAct]

theorem piCode_end (a b : Code) (u : Dim) (c : Nat) (f g : Code) (v : Dim) (x : Code)
    {i : Bool} (h : v c = .inl i) :
    glueCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofNat c •ₐ f •ₐ g •ₐ ofDim v •ₐ x =
      (if i then g else f) •ₐ ofDim (Dim.ins c ≫ᵈ v) •ₐ x := by
  cases i <;> simp [glueCode, piCode, sectionGlue, h, sectionEnd]

theorem piCode_mix (a b : Code) (u : Dim) (c : Nat) (f g : Code) (v : Dim) (x : Code)
    {d : Nat} (h : v c = .inr d) :
    glueCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofNat c •ₐ f •ₐ g •ₐ ofDim v •ₐ x =
      glueCode (b •ₐ ofDim (u ≫ᵈ v) •ₐ x) •ₐ ofDim Dim.id •ₐ ofNat d
        •ₐ (f •ₐ ofDim (Dim.cut v c d)
          •ₐ (actCode a •ₐ ofDim (u ≫ᵈ v) •ₐ ofDim (Dim.face d false) •ₐ x))
        •ₐ (g •ₐ ofDim (Dim.cut v c d)
          •ₐ (actCode a •ₐ ofDim (u ≫ᵈ v) •ₐ ofDim (Dim.face d true) •ₐ x)) := by
  simp [glueCode, actCode, piCode, sectionGlue, h, sectionMix, sectionFace]

variable {X Y : Type} [Inhabited Y]

structure PiReal (A : Fam X) (B : Dim → X → Fam Y) (u : Dim)
    (f : Dim → X → Y) (p : Code) : Prop where
  app (v : Dim) ⦃x : X⦄ ⦃q : Code⦄ (hx : A.real (u ≫ᵈ v) x q) :
    (B (u ≫ᵈ v) x).real Dim.id (f v x) (p •ₐ ofDim v •ₐ q)
  nat (v w : Dim) ⦃x : X⦄ (hx : A.ok (u ≫ᵈ v) x) :
    (B (u ≫ᵈ v) x).act Dim.id w (f v x) =
      f (v ≫ᵈ w) (A.act (u ≫ᵈ v) w x)
  bad (v : Dim) (x : X) (hx : ¬ A.ok (u ≫ᵈ v) x) : f v x = default

def piFill (A : Fam X) (B : Dim → X → Fam Y) (u : Dim) (c : Nat)
    (f g : Dim → X → Y) (v : Dim) (x : X) : Y :=
  match v c with
  | .inl i => (if i then g else f) (Dim.ins c ≫ᵈ v) x
  | .inr d =>
    let w := Dim.cut v c d
    (B (u ≫ᵈ v) x).glue Dim.id d
      (f w (A.act (u ≫ᵈ v) (Dim.face d false) x))
      (g w (A.act (u ≫ᵈ v) (Dim.face d true) x))

def pi (A : Fam X) (B : Dim → X → Fam Y) : Fam (Dim → X → Y) where
  real := PiReal A B
  pt u v x := if A.ok (u ≫ᵈ v) x then (B (u ≫ᵈ v) x).pt Dim.id else default
  act _ v f w x := f (v ≫ᵈ w) x
  glue u c f g v x :=
    if A.ok (u ≫ᵈ v) x then piFill A B u c f g v x else default

theorem pi_act (A : Fam X) (B : Dim → X → Fam Y) (u v : Dim)
    (f : Dim → X → Y) (w : Dim) (x : X) :
    (A.pi B).act u v f w x = f (v ≫ᵈ w) x := rfl

theorem pi_pt (A : Fam X) (B : Dim → X → Fam Y) (u v : Dim) (x : X) :
    (A.pi B).pt u v x = if A.ok (u ≫ᵈ v) x then (B (u ≫ᵈ v) x).pt Dim.id
      else default := rfl

theorem pi_real {A : Fam X} {B : Dim → X → Fam Y} {u : Dim}
    {f : Dim → X → Y} {p : Code} :
    (A.pi B).real u f p ↔ PiReal A B u f p := Iff.rfl

theorem Modest.pi {A : Fam X} {B : Dim → X → Fam Y}
    (hb : ∀ ⦃u x⦄, A.ok u x → (B u x).Modest) : (A.pi B).Modest := by
  intro u f g p hf hg
  change PiReal A B u f p at hf
  change PiReal A B u g p at hg
  funext v x
  by_cases h : A.ok (u ≫ᵈ v) x
  · obtain ⟨q,hx⟩ := h
    exact hb ⟨q,hx⟩ (hf.app v hx) (hg.app v hx)
  · rw [hf.bad v x h, hg.bad v x h]

theorem pull_pi (A : Fam X) (B : Dim → X → Fam Y) (u : Dim) :
    (A.pi B).pull u = (A.pull u).pi (fun v x => B (u ≫ᵈ v) x) := by
  unfold pull pi
  congr 1
  · funext v f p
    apply propext
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro w x q hx
        exact Dim.comp_assoc u v w ▸ h.app w (by simpa [ok, Dim.comp_assoc] using hx)
      · intro w z x hx
        simpa only [Dim.comp_assoc] using h.nat w z (x := x) (by simpa [ok, Dim.comp_assoc] using hx)
      · intro w x hx
        exact h.bad w x (by simpa [ok, Dim.comp_assoc] using hx)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro w x q hx
        simpa only [Dim.comp_assoc] using h.app w (x := x) (q := q)
          (by simpa [ok, Dim.comp_assoc] using hx)
      · intro w z x hx
        simpa only [Dim.comp_assoc] using h.nat w z (x := x) (by simpa [ok, Dim.comp_assoc] using hx)
      · intro w x hx
        exact h.bad w x (by simpa [ok, Dim.comp_assoc] using hx)
  · funext v w x
    simp [Dim.comp_assoc, ok]
    congr 1
  · funext v c f g w x
    simp [Dim.comp_assoc, piFill, ok]
    congr 1

variable {A : Fam X} {B : Dim → X → Fam Y} {a b : Code}
    {u v w : Dim} {c d : Nat} {f g : Dim → X → Y} {p q : Code} {x : X}

omit [Inhabited Y] in
theorem piFill_end {i : Bool} (h : v c = .inl i) :
    piFill A B u c f g v x = (if i then g else f) (Dim.ins c ≫ᵈ v) x := by
  simp only [piFill, h]

omit [Inhabited Y] in
theorem piFill_mix (h : v c = .inr d) :
    piFill A B u c f g v x =
      (B (u ≫ᵈ v) x).glue Dim.id d
        (f (Dim.cut v c d) (A.act (u ≫ᵈ v) (Dim.face d false) x))
        (g (Dim.cut v c d) (A.act (u ≫ᵈ v) (Dim.face d true) x)) := by
  simp only [piFill, h]

omit [Inhabited Y] in
private theorem fill_reindex (h : v c = .inr d) :
    piFill A B u c f g (v ≫ᵈ w) x =
    piFill A B (u ≫ᵈ v) d (fun r => f (Dim.cut v c d ≫ᵈ r))
      (fun r => g (Dim.cut v c d ≫ᵈ r)) w x := by
  cases hw : w d with
  | inl i =>
    rw [piFill_end ((Dim.comp_inr h w).trans hw), piFill_end hw]
    cases i <;> simp [← Dim.comp_assoc, Dim.cut_ins h]
  | inr e =>
    rw [piFill_mix ((Dim.comp_inr h w).trans hw), piFill_mix hw, Dim.cut_comp h hw, Dim.comp_assoc]

theorem pi_glue (A : Fam X) (B : Dim → X → Fam Y) (u : Dim) (c : Nat)
    (f g : Dim → X → Y) (v : Dim) (x : X) :
    (A.pi B).glue u c f g v x = if A.ok (u ≫ᵈ v) x then piFill A B u c f g v x
      else default := rfl

theorem Laws.pi (A : Fam X) (B : Dim → X → Fam Y) : (A.pi B).Laws where
  id := by
    intro u f _
    funext v x
    simp only [pi_act, Dim.id_comp]
  comp := by
    intro u v w f _
    funext t x
    simp only [pi_act, Dim.comp_assoc]
  pt := by
    intro u v
    funext w x
    simp only [pi_act, pi_pt, Dim.comp_assoc]
  face := by
    intro u c i f g hf hg
    obtain ⟨p,hf⟩ := hf
    obtain ⟨q,hg⟩ := hg
    change PiReal A B _ f p at hf
    change PiReal A B _ g q at hg
    funext v x
    have hv := Dim.comp_inl (Dim.face_self c i) v
    simp only [pi_act, pi_glue, piFill_end hv, ← Dim.comp_assoc, Dim.ins_face, Dim.id_comp]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split
      · rfl
      · exact (hf.bad v x (by assumption)).symm
    · split
      · rfl
      · exact (hg.bad v x (by assumption)).symm
  glue := by
    intro u v c d h f g _ _
    funext w x
    simp only [pi_act, pi_glue, Dim.comp_assoc]
    exact congrArg (fun z => if A.ok (u ≫ᵈ (v ≫ᵈ w)) x then z else default)
      (fill_reindex (A := A) (B := B) (u := u) (w := w) (f := f) (g := g) (x := x) h)

private theorem pi_pt_real (ha : A.Valid a) (hb : Dep A B b) (u : Dim) :
    PiReal A B u ((A.pi B).pt u) (baseCode (piCode •ₐ a •ₐ b) •ₐ ofDim u) where
  app := by
    intro v x p hx
    rw [pi_pt, ite_eq_left (show A.ok _ _ from ⟨_, hx⟩), piCode_pt]
    exact (hb.valid hx).tr.pt _
  nat := by
    intro v w x hx
    have hw := ha.tr.act_ok w hx
    rw [Dim.comp_assoc] at hw
    obtain ⟨_,hr⟩ := hx
    rw [pi_pt, ite_eq_left (show A.ok _ _ from ⟨_, hr⟩), pi_pt, ite_eq_left hw,
      ← Dim.comp_assoc, hb.nat w ⟨_, hr⟩, pull_pt, (hb.valid hr).laws.pt, Dim.id_comp, Dim.comp_id]
  bad := by
    intro v x hx
    rw [pi_pt, ite_eq_right hx]

private theorem pi_act_real (v : Dim) (hf : PiReal A B u f p) :
    PiReal A B (u ≫ᵈ v) ((A.pi B).act u v f)
      (actCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofDim v •ₐ p) where
  app := by
    intro w x q hx
    rw [pi_act, piCode_act, Dim.comp_assoc]
    exact hf.app _ (by rwa [← Dim.comp_assoc])
  nat := by
    intro w z x hx
    simp only [pi_act, ← Dim.comp_assoc]
    rw [Dim.comp_assoc u v w]
    exact hf.nat _ _ (by rwa [← Dim.comp_assoc])
  bad := by
    intro w x hx
    exact hf.bad _ _ (by rwa [← Dim.comp_assoc])

private theorem face_index (u : Dim) (h : v c = .inr d) (i : Bool) :
    (u ≫ᵈ Dim.face c i) ≫ᵈ Dim.cut v c d = (u ≫ᵈ v) ≫ᵈ Dim.face d i := by
  rw [Dim.comp_assoc, Dim.face_cut h, Dim.comp_assoc]

private theorem face_index_end (u : Dim) {i : Bool} (h : v c = .inl i) :
    (u ≫ᵈ Dim.face c i) ≫ᵈ (Dim.ins c ≫ᵈ v) = u ≫ᵈ v := by
  rw [Dim.comp_assoc, Dim.face_factor h]

private theorem pi_face_app (ha : A.Valid a) (hb : Dep A B b) (h : v c = .inr d)
    (i : Bool) (hf : PiReal A B (u ≫ᵈ Dim.face c i) f p)
    {r : Code} (hx : A.real (u ≫ᵈ v) x r) :
    (B (u ≫ᵈ v) x).real (Dim.id ≫ᵈ Dim.face d i)
      (f (Dim.cut v c d) (A.act (u ≫ᵈ v) (Dim.face d i) x))
      (p •ₐ ofDim (Dim.cut v c d) •ₐ
        (actCode a •ₐ ofDim (u ≫ᵈ v) •ₐ ofDim (Dim.face d i) •ₐ r)) := by
  have hx' := ha.tr.act (Dim.face d i) hx
  have h' := hf.app (Dim.cut v c d) (x := A.act _ _ x)
    (q := actCode a •ₐ ofDim (u ≫ᵈ v) •ₐ ofDim (Dim.face d i) •ₐ r)
    (by rw [face_index u h i]; exact hx')
  rw [face_index u h i, hb.nat _ ⟨_, hx⟩, pull_real, Dim.comp_id] at h'
  rwa [Dim.id_comp]

private theorem pi_face_nat (ha : A.Valid a) (hb : Dep A B b) (h : v c = .inr d)
    (i : Bool) (hf : PiReal A B (u ≫ᵈ Dim.face c i) f p)
    (hx : A.ok (u ≫ᵈ v) x) (w : Dim) :
    (B (u ≫ᵈ v) x).act (Dim.face d i) w
      (f (Dim.cut v c d) (A.act (u ≫ᵈ v) (Dim.face d i) x)) =
      f (Dim.cut v c d ≫ᵈ w) (A.act (u ≫ᵈ v) (Dim.face d i ≫ᵈ w) x) := by
  have hx' := ha.tr.act_ok (Dim.face d i) hx
  have h' := hf.nat (Dim.cut v c d) w (x := A.act (u ≫ᵈ v) (Dim.face d i) x)
    (by rw [face_index u h i]; exact hx')
  rw [face_index u h i, hb.nat _ hx, pull_act, Dim.comp_id, ha.laws.comp _ _ hx] at h'
  exact h'

private theorem pi_fill_real (ha : A.Valid a) (hb : Dep A B b)
    (hf : PiReal A B (u ≫ᵈ Dim.face c false) f p)
    (hg : PiReal A B (u ≫ᵈ Dim.face c true) g q)
    {r : Code} (hx : A.real (u ≫ᵈ v) x r) :
    (B (u ≫ᵈ v) x).real Dim.id (piFill A B u c f g v x)
      (glueCode (piCode •ₐ a •ₐ b) •ₐ ofDim u •ₐ ofNat c •ₐ p •ₐ q •ₐ ofDim v •ₐ r) := by
  cases hv : v c with
  | inl i =>
    rw [piFill_end hv, piCode_end _ _ _ _ _ _ _ _ hv]
    cases i
    · have hh := hf.app (Dim.ins c ≫ᵈ v) (x := x) (q := r)
        (by rwa [face_index_end u hv])
      rwa [face_index_end u hv] at hh
    · have hh := hg.app (Dim.ins c ≫ᵈ v) (x := x) (q := r)
        (by rwa [face_index_end u hv])
      rwa [face_index_end u hv] at hh
  | inr d =>
    rw [piFill_mix hv, piCode_mix _ _ _ _ _ _ _ _ hv]
    exact (hb.valid hx).tr.glue _ _ (pi_face_app ha hb hv false hf hx)
      (pi_face_app ha hb hv true hg hx)

private theorem pi_fill_nat (ha : A.Valid a) (hb : Dep A B b)
    (hf : PiReal A B (u ≫ᵈ Dim.face c false) f p)
    (hg : PiReal A B (u ≫ᵈ Dim.face c true) g q)
    {r : Code} (hx : A.real (u ≫ᵈ v) x r) (w : Dim) :
    (B (u ≫ᵈ v) x).act Dim.id w (piFill A B u c f g v x) =
      piFill A B u c f g (v ≫ᵈ w) (A.act (u ≫ᵈ v) w x) := by
  cases hv : v c with
  | inl i =>
    rw [piFill_end hv, piFill_end (Dim.comp_inl hv w), ← Dim.comp_assoc]
    cases i
    · have hh := hf.nat (Dim.ins c ≫ᵈ v) w (x := x)
        (by rw [face_index_end u hv]; exact ⟨_, hx⟩)
      rwa [face_index_end u hv] at hh
    · have hh := hg.nat (Dim.ins c ≫ᵈ v) w (x := x)
        (by rw [face_index_end u hv]; exact ⟨_, hx⟩)
      rwa [face_index_end u hv] at hh
  | inr d =>
    rw [piFill_mix hv]
    have h₀ := pi_face_app ha hb hv false hf hx
    have h₁ := pi_face_app ha hb hv true hg hx
    have L := (hb.valid hx).laws
    have H := (hb.valid hx).tr.glue Dim.id d h₀ h₁
    cases hw : w d with
    | inl i =>
      rw [piFill_end ((Dim.comp_inr hv w).trans hw)]
      have eq := L.comp (Dim.face d i) (Dim.ins d ≫ᵈ w) ⟨_, H⟩
      rw [L.face Dim.id d i ⟨_,h₀⟩ ⟨_,h₁⟩, Dim.face_factor hw, Dim.id_comp] at eq
      rw [← eq, ← Dim.comp_assoc, ← Dim.cut_ins hv, Dim.comp_assoc _ (Dim.ins d)]
      cases i
      · simpa [Dim.face_factor hw] using pi_face_nat ha hb hv false hf ⟨_, hx⟩ (Dim.ins d ≫ᵈ w)
      · simpa [Dim.face_factor hw] using pi_face_nat ha hb hv true hg ⟨_, hx⟩ (Dim.ins d ≫ᵈ w)
    | inr e =>
      rw [L.glue _ _ _ _ hw ⟨_,h₀⟩ ⟨_,h₁⟩,
        piFill_mix ((Dim.comp_inr hv w).trans hw), ← Dim.comp_assoc, hb.nat w ⟨_,hx⟩,
        pull_glue, Dim.comp_id, Dim.id_comp, Dim.id_comp, Dim.id_comp,
        pi_face_nat ha hb hv false hf ⟨_,hx⟩,
        pi_face_nat ha hb hv true hg ⟨_,hx⟩,
        Dim.cut_comp hv hw, Dim.face_cut hw false, Dim.face_cut hw true,
        ← ha.laws.comp _ _ ⟨_,hx⟩, ← ha.laws.comp _ _ ⟨_,hx⟩]

theorem Tr.pi (ha : A.Valid a) (hb : Dep A B b) :
    (A.pi B).Tr (piCode •ₐ a •ₐ b) where
  pt := pi_pt_real ha hb
  act := fun _ v _ _ hf => pi_act_real v hf
  glue := by
    intro u c f g p q hf hg
    change PiReal A B _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro v x r hx
      rw [pi_glue, ite_eq_left (show A.ok _ _ from ⟨_, hx⟩)]
      exact pi_fill_real ha hb hf hg hx
    · intro v w x hx
      have hw := ha.tr.act_ok w hx
      rw [Dim.comp_assoc] at hw
      rw [pi_glue, ite_eq_left hx, pi_glue, ite_eq_left hw]
      obtain ⟨_, hr⟩ := hx
      exact pi_fill_nat ha hb hf hg hr w
    · intro v x hx
      exact ite_eq_right hx

theorem Valid.pi (ha : A.Valid a) (hb : Dep A B b) :
    (A.pi B).Valid (piCode •ₐ a •ₐ b) :=
  ⟨Laws.pi _ _, Tr.pi ha hb⟩

end
end FomegaCollapse.Fam
