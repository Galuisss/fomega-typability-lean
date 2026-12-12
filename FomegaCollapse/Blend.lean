import FomegaCollapse.Pack
import FomegaCollapse.Product

namespace FomegaCollapse.Fam

open Dim Code
variable {A B : Fam Point} {a b : Code} {c d : Nat} {u v : Dim} {i : Bool}

private def side (A B : Fam Point) (i : Bool) : Fam Point := if i then B else A
private def get (p : Point × Point) (i : Bool) : Point := if i then p.2 else p.1

/-- A coordinate not yet evaluated stores one point from each family. -/
noncomputable def blend (c : Nat) (A B : Fam Point) : Fam Point where
  real u := match u c with
    | .inl i => (side A B i).real (ins c ≫ᵈ u)
    | .inr _ => (A.prod B).pack.real (ins c ≫ᵈ u)
  pt u := match u c with
    | .inl i => (side A B i).pt (ins c ≫ᵈ u)
    | .inr _ => (A.prod B).pack.pt (ins c ≫ᵈ u)
  act u v x :=
    let w := ins c ≫ᵈ u
    match u c with
    | .inl i => (side A B i).act w v x
    | .inr d =>
      match v d with
      | .inl i => (side A B i).act w v (get ((A.prod B).unpack w x) i)
      | .inr _ => (A.prod B).pack.act w v x
  glue u k x y :=
    let w := ins c ≫ᵈ u
    match u c with
    | .inl i => (side A B i).glue w k x y
    | .inr d =>
      if d = k then
        (A.prod B).embed w (A.act (w ≫ᵈ face k false) (ins k) x,
          B.act (w ≫ᵈ face k true) (ins k) y)
      else (A.prod B).pack.glue w k x y

private theorem fam_ext {X : Type} {A B : Fam X}
    (r : ∀ u, A.real u = B.real u) (p : ∀ u, A.pt u = B.pt u)
    (s : ∀ u v x, A.act u v x = B.act u v x)
    (g : ∀ u i x y, A.glue u i x y = B.glue u i x y) : A = B := by
  have rr := funext r
  have pp := funext p
  have ss := funext fun u => funext fun v => funext (s u v)
  have gg := funext fun u => funext fun i => funext fun x => funext (g u i x)
  cases A; cases B
  simp_all

theorem blend_pull_inl (A B : Fam Point) (h : v c = .inl i) :
    (blend c A B).pull v = (if i then B else A).pull (ins c ≫ᵈ v) := by
  apply fam_ext <;> intros <;> simp [pull, blend, side, Dim.comp_inl h, Dim.comp_assoc]

theorem blend_pull_inr (A B : Fam Point) (h : v c = .inr d) :
    (blend c A B).pull v = blend d (A.pull (cut v c d)) (B.pull (cut v c d)) := by
  have e (w : Dim) : cut v c d ≫ᵈ (ins d ≫ᵈ w) = ins c ≫ᵈ (v ≫ᵈ w) := by
    rw [← Dim.comp_assoc, Dim.cut_ins h, Dim.comp_assoc]
  have s (i : Bool) : side (A.pull (cut v c d)) (B.pull (cut v c d)) i =
      (side A B i).pull (cut v c d) := by cases i <;> rfl
  have r (C : Fam Point) (w z : Dim) : (C.pull w).real z = C.real (w ≫ᵈ z) := rfl
  apply fam_ext <;> intros <;>
    simp only [r,pull_pt,pull_act,pull_glue,blend,Dim.comp_inr h,prod_pull,
      pack_pull,embed_pull,unpack_pull,s,e,← Dim.comp_assoc]

theorem Modest.blend (ma : A.Modest) (mb : B.Modest) (c : Nat) :
    (Fam.blend c A B).Modest := by
  intro u x y p hx hy
  cases h : u c with
  | inl i =>
    cases i <;> simp only [Fam.blend,h,side,Bool.false_eq_true, ↓reduceIte] at hx hy
    · exact ma hx hy
    · exact mb hx hy
  | inr d =>
    simp only [Fam.blend,h] at hx hy
    exact (A.prod B).pack_modest hx hy

theorem blend_real_inl (A B : Fam Point) (h : u c = .inl i) :
    (blend c A B).real u = (if i then B else A).real (ins c ≫ᵈ u) := by
  simp [blend,h,side]

theorem blend_real_inr (A B : Fam Point) (h : u c = .inr d) :
    (blend c A B).real u = (A.prod B).pack.real (ins c ≫ᵈ u) := by
  simp [blend,h]

theorem blend_pt_inl (A B : Fam Point) (h : u c = .inl i) :
    (blend c A B).pt u = (if i then B else A).pt (ins c ≫ᵈ u) := by
  simp [blend,h,side]

theorem blend_pt_inr (A B : Fam Point) (h : u c = .inr d) :
    (blend c A B).pt u = (A.prod B).pack.pt (ins c ≫ᵈ u) := by
  simp only [blend,h]

theorem blend_act_inl (A B : Fam Point) (h : u c = .inl i) (v : Dim) :
    (blend c A B).act u v = (if i then B else A).act (ins c ≫ᵈ u) v := by
  funext; simp [blend,h,side]

theorem blend_act_inr (A B : Fam Point) {e : Nat} (h : u c = .inr d) (k : v d = .inr e) :
    (blend c A B).act u v = (A.prod B).pack.act (ins c ≫ᵈ u) v := by
  funext; simp only [blend,h,k]

theorem blend_act_drop (A B : Fam Point) (h : u c = .inr d) (k : v d = .inl i) (x : Point) :
    (blend c A B).act u v x =
      (if i then B else A).act (ins c ≫ᵈ u) v
        (if i then ((A.prod B).unpack (ins c ≫ᵈ u) x).2
              else ((A.prod B).unpack (ins c ≫ᵈ u) x).1) := by
  simp only [blend,h,k,side,get]

theorem blend_glue_inl (A B : Fam Point) (h : u c = .inl i) (k : Nat) :
    (blend c A B).glue u k = (if i then B else A).glue (ins c ≫ᵈ u) k := by
  funext x y; simp only [blend,h,side]

theorem blend_glue_other (A B : Fam Point) (h : u c = .inr d) {k : Nat} (ne : d ≠ k) :
    (blend c A B).glue u k = (A.prod B).pack.glue (ins c ≫ᵈ u) k := by
  funext x y; simp only [blend,h,ne,↓reduceIte]

theorem blend_glue_here (A B : Fam Point) (h : u c = .inr d) (x y : Point) :
    (blend c A B).glue u d x y = (A.prod B).embed (ins c ≫ᵈ u)
      (A.act (ins c ≫ᵈ u ≫ᵈ face d false) (ins d) x,
       B.act (ins c ≫ᵈ u ≫ᵈ face d true) (ins d) y) := by
  simp only [blend,h,↓reduceIte]

private theorem sideValid (ha : A.Valid a) (hb : B.Valid b) (i : Bool) :
    (if i then B else A).Valid (if i then b else a) := by cases i <;> assumption

private theorem blend_ok_inr (h : u c = .inr d) {x : Point} (hx : (blend c A B).ok u x) :
    ∃ p, (A.prod B).ok (ins c ≫ᵈ u) p ∧ (A.prod B).embed (ins c ≫ᵈ u) p = x := by
  obtain ⟨k,hk⟩ := hx
  rw [blend_real_inr A B h] at hk
  obtain ⟨p, hp, e⟩ := hk
  exact ⟨p,⟨k,hp⟩,e⟩

private theorem blend_id (ha : A.Valid a) (hb : B.Valid b) {x : Point}
    (hx : (blend c A B).ok u x) : (blend c A B).act u Dim.id x = x := by
  cases h : u c with
  | inl i =>
    rw [blend_act_inl A B h]
    exact (sideValid ha hb i).laws.id (by rwa [ok,blend_real_inl A B h] at hx)
  | inr d =>
    rw [blend_act_inr A B h (Dim.id_apply _)]
    exact (ha.prod hb).pack.laws.id (by rwa [ok,blend_real_inr A B h] at hx)

private theorem blend_pt (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (c : Nat) (u v : Dim) : (blend c A B).act u v ((blend c A B).pt u) =
      (blend c A B).pt (u ≫ᵈ v) := by
  cases h : u c with
  | inl i =>
    rw [blend_act_inl A B h, blend_pt_inl A B h, blend_pt_inl A B (Dim.comp_inl h v),
        (sideValid ha hb i).laws.pt, Dim.comp_assoc]
  | inr d =>
    rw [blend_pt_inr A B h]
    cases k : v d with
    | inr e =>
      rw [blend_act_inr A B h k, blend_pt_inr A B ((Dim.comp_inr h v).trans k),
          (ha.prod hb).pack.laws.pt, Dim.comp_assoc]
    | inl i =>
      rw [blend_act_drop A B h k, blend_pt_inl A B ((Dim.comp_inr h v).trans k),
          pack_pt, (ma.prod mb).unpack_embed ((ha.prod hb).tr.pt_ok _)]
      cases i <;> simp [prod, ha.laws.pt, hb.laws.pt, Dim.comp_assoc]

private theorem blend_comp (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (v w : Dim) {x : Point} (hx : (blend c A B).ok u x) :
    (blend c A B).act (u ≫ᵈ v) w ((blend c A B).act u v x) =
      (blend c A B).act u (v ≫ᵈ w) x := by
  cases h : u c with
  | inl i =>
    rw [blend_act_inl A B h, blend_act_inl A B h, blend_act_inl A B (Dim.comp_inl h v),
        ← Dim.comp_assoc]
    rw [ok, blend_real_inl A B h] at hx
    exact (sideValid ha hb i).laws.comp v w hx
  | inr d =>
    obtain ⟨p,hp,rfl⟩ := blend_ok_inr h hx
    cases k : v d with
    | inl i =>
      rw [blend_act_inl A B ((Dim.comp_inr h v).trans k), blend_act_drop A B h k,
          blend_act_drop A B h (Dim.comp_inl k w), (ma.prod mb).unpack_embed hp,
          ← Dim.comp_assoc]
      rw [prod_ok] at hp
      cases i
      · exact ha.laws.comp v w hp.1
      · exact hb.laws.comp v w hp.2
    | inr e =>
      have hv := (Dim.comp_inr h v).trans k
      rw [blend_act_inr A B h k, (ha.prod hb).act_embed v hp]
      cases l : w e with
      | inr f =>
        rw [blend_act_inr A B hv l, blend_act_inr A B h ((Dim.comp_inr k w).trans l),
            ← Dim.comp_assoc, (ha.prod hb).act_embed _ ((ha.prod hb).tr.act_ok _ hp),
            (ha.prod hb).act_embed _ hp, (ha.prod hb).laws.comp _ _ hp, Dim.comp_assoc]
      | inl i =>
        rw [blend_act_drop A B hv l, blend_act_drop A B h ((Dim.comp_inr k w).trans l),
            ← Dim.comp_assoc, (ma.prod mb).unpack_embed ((ha.prod hb).tr.act_ok v hp),
            (ma.prod mb).unpack_embed hp]
        rw [prod_ok] at hp
        cases i
        · exact ha.laws.comp v w hp.1
        · exact hb.laws.comp v w hp.2

private theorem fixed (h : u c = .inr d) (i : Bool) :
    ins c ≫ᵈ u ≫ᵈ face d i ≫ᵈ ins d = ins c ≫ᵈ u := by
  apply Dim.omit_ins
  intro n e
  exact skip_ne c n (u.inj (show u (skip c n) = .inr d from e) h)

private theorem here (h : u c = .inr d) (i : Bool) :
    (u ≫ᵈ face d i) c = .inl i := by rw [Dim.comp_inr h, Dim.face_self]

private theorem other (h : u c = .inr (skip d r)) (i : Bool) :
    (u ≫ᵈ face d i) c = .inr r := by rw [Dim.comp_inr h, Dim.face_skip]

private theorem bind_ok (ha : A.Valid a) (hb : B.Valid b) (h : u c = .inr d)
    {x y : Point}
    (hx : A.ok (ins c ≫ᵈ u ≫ᵈ face d false) x)
    (hy : B.ok (ins c ≫ᵈ u ≫ᵈ face d true) y) :
    (A.prod B).ok (ins c ≫ᵈ u)
      (A.act (ins c ≫ᵈ u ≫ᵈ face d false) (ins d) x,
       B.act (ins c ≫ᵈ u ≫ᵈ face d true) (ins d) y) := by
  rw [prod_ok]
  exact ⟨by simpa only [fixed h] using ha.tr.act_ok (ins d) hx,
         by simpa only [fixed h] using hb.tr.act_ok (ins d) hy⟩

private theorem blend_face (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (c : Nat) (u : Dim) (k : Nat) (i : Bool) {x y : Point}
    (hx : (blend c A B).ok (u ≫ᵈ face k false) x)
    (hy : (blend c A B).ok (u ≫ᵈ face k true) y) :
    (blend c A B).act u (face k i) ((blend c A B).glue u k x y)
      = (if i then y else x) := by
  cases h : u c with
  | inl j =>
    simp only [ok, blend_real_inl A B (Dim.comp_inl h _), ← Dim.comp_assoc] at hx hy
    rw [blend_act_inl A B h, blend_glue_inl A B h]
    exact (sideValid ha hb j).laws.face _ _ _ hx hy
  | inr d =>
    rcases eq_or_skip k d with rfl | ⟨r, rfl⟩
    · rw [ok,blend_real_inl A B (here h false),← Dim.comp_assoc] at hx
      rw [ok,blend_real_inl A B (here h true),← Dim.comp_assoc] at hy
      have hxy := bind_ok ha hb h hx hy
      rw [blend_glue_here A B h, blend_act_drop A B h (face_self _ _),
          (ma.prod mb).unpack_embed hxy]
      cases i
      · have hl := ha.laws.comp (ins d) (face d false) hx
        simpa [fixed h, Dim.ins_face, ha.laws.id hx] using hl
      · have hl := hb.laws.comp (ins d) (face d true) hy
        simpa [fixed h, Dim.ins_face, hb.laws.id hy] using hl
    · simp only [ok, blend_real_inr A B (other h _), ← Dim.comp_assoc] at hx hy
      rw [blend_act_inr A B h (face_skip _ _ _), blend_glue_other A B h (skip_ne _ _)]
      exact (ha.prod hb).pack.laws.face _ _ _ hx hy

/-- At the distinguished coordinate we glue by weakening a point from each face.
    This square moves that weakening past a substitution preserving the coordinate. -/
private theorem side_square {k j : Nat} (h : v k = .inr j)
    (hi : u c = .inr k) (ha : A.Valid a) {x : Point}
    (hx : A.ok (ins c ≫ᵈ u ≫ᵈ face k i) x) :
    A.act (ins c ≫ᵈ u) v (A.act (ins c ≫ᵈ u ≫ᵈ face k i) (ins k) x) =
      A.act (ins c ≫ᵈ (u ≫ᵈ v) ≫ᵈ face j i) (ins j)
        (A.act (ins c ≫ᵈ (u ≫ᵈ face k i)) (cut v k j) x) := by
  have h₁ := ha.laws.comp (ins k) v hx
  have h₂ := ha.laws.comp (cut v k j) (ins j) hx
  rw [fixed hi i] at h₁
  rw [cut_ins h] at h₂
  rw [h₁]
  simpa only [Dim.comp_assoc,Dim.face_cut h] using h₂.symm

private theorem blend_glue (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (c : Nat) (u v : Dim) (k j : Nat) (h : v k = .inr j) {x y : Point}
    (hx : (blend c A B).ok (u ≫ᵈ face k false) x)
    (hy : (blend c A B).ok (u ≫ᵈ face k true) y) :
    (blend c A B).act u v ((blend c A B).glue u k x y) =
      (blend c A B).glue (u ≫ᵈ v) j
        ((blend c A B).act (u ≫ᵈ face k false) (cut v k j) x)
        ((blend c A B).act (u ≫ᵈ face k true) (cut v k j) y) := by
  cases hi : u c with
  | inl l =>
    simp only [ok, blend_real_inl A B (Dim.comp_inl hi _), ← Dim.comp_assoc] at hx hy
    simp only [blend_act_inl A B hi, blend_glue_inl A B hi,
      blend_act_inl A B (Dim.comp_inl hi _), blend_glue_inl A B (Dim.comp_inl hi _),
      ← Dim.comp_assoc]
    exact (sideValid ha hb l).laws.glue _ v _ _ h hx hy
  | inr d =>
    rcases eq_or_skip k d with rfl | ⟨r, rfl⟩
    · rw [ok,blend_real_inl A B (here hi false),← Dim.comp_assoc] at hx
      rw [ok,blend_real_inl A B (here hi true),← Dim.comp_assoc] at hy
      rw [blend_glue_here A B hi, blend_act_inr A B hi h, (ha.prod hb).act_embed _
          (bind_ok ha hb hi hx hy), blend_glue_here A B ((Dim.comp_inr hi v).trans h),
          blend_act_inl A B (here hi false), blend_act_inl A B (here hi true),
          Dim.comp_assoc (ins c) u v]
      exact congrArg _ (Prod.ext (side_square h hi ha (i := false) hx)
        (side_square h hi hb (i := true) hy))
    · have hi₀ := other hi false
      have hi₁ := other hi true
      cases e : v (skip k r) with
      | inr l =>
        rcases eq_or_skip j l with rfl | ⟨s, rfl⟩
        · exact (skip_ne k r (v.inj e h)).elim
        have he : cut v k j r = .inr s := by
          simp [cut, Dim.comp_apply, e]
        simp only [ok,blend_real_inr A B hi₀,blend_real_inr A B hi₁,← Dim.comp_assoc] at hx hy
        rw [blend_glue_other A B hi (skip_ne _ _), blend_act_inr A B hi e,
            blend_glue_other A B ((Dim.comp_inr hi v).trans e) (skip_ne _ _),
            blend_act_inr A B hi₀ he, blend_act_inr A B hi₁ he]
        simp only [← Dim.comp_assoc]
        exact (ha.prod hb).pack.laws.glue _ v _ _ h hx hy
      | inl l =>
        have he : cut v k j r = .inl l := by simp [cut, Dim.comp_apply, e]
        obtain ⟨p,hp,rfl⟩ := blend_ok_inr hi₀ hx
        obtain ⟨q,hq,rfl⟩ := blend_ok_inr hi₁ hy
        rw [blend_glue_other A B hi (skip_ne _ _), blend_act_drop A B hi e,
            blend_glue_inl A B ((Dim.comp_inr hi v).trans e),
            blend_act_drop A B hi₀ he, blend_act_drop A B hi₁ he,
            (ma.prod mb).unpack_embed hp, (ma.prod mb).unpack_embed hq]
        simp only [← Dim.comp_assoc] at hp hq ⊢
        rw [(ha.prod hb).glue_embed _ _ hp hq,
            (ma.prod mb).unpack_embed ((ha.prod hb).tr.glue_ok _ _ hp hq)]
        rw [prod_ok] at hp hq
        cases l
        · exact ha.laws.glue _ _ _ _ h hp.1 hq.1
        · exact hb.laws.glue _ _ _ _ h hp.2 hq.2

/-- First inspect dimensions, then act on the two family trackers. -/
private def bBase : Code := onNat fun c => onDim fun u =>
  let w := ofDim (ins c ≫ᵈ u)
  match u c with
  | .inl false => cl% (fun a _b => fst •ₐ a •ₐ w)
  | .inl true  => cl% (fun _a b => fst •ₐ b •ₐ w)
  | .inr _ => cl% (fun a b => fst •ₐ (prodCode •ₐ a •ₐ b) •ₐ w)

private def bAct : Code := onNat fun c => onDim fun u => onDim fun v =>
  let w := ofDim (ins c ≫ᵈ u)
  match u c with
  | .inl false => cl% (fun a _b => fst •ₐ (snd •ₐ a) •ₐ w •ₐ ofDim v)
  | .inl true  => cl% (fun _a b => fst •ₐ (snd •ₐ b) •ₐ w •ₐ ofDim v)
  | .inr d =>
    match v d with
    | .inl false => cl% (fun a _b p => fst •ₐ (snd •ₐ a) •ₐ w •ₐ ofDim v •ₐ (fst •ₐ p))
    | .inl true  => cl% (fun _a b p => fst •ₐ (snd •ₐ b) •ₐ w •ₐ ofDim v •ₐ (snd •ₐ p))
    | .inr _ => cl% (fun a b => fst •ₐ (snd •ₐ (prodCode •ₐ a •ₐ b)) •ₐ w •ₐ ofDim v)

private def bGlue : Code := onNat fun c => onDim fun u => onNat fun k =>
  let w := ins c ≫ᵈ u
  match u c with
  | .inl false => cl% (fun a _b => snd •ₐ (snd •ₐ a) •ₐ ofDim w •ₐ ofNat k)
  | .inl true  => cl% (fun _a b => snd •ₐ (snd •ₐ b) •ₐ ofDim w •ₐ ofNat k)
  | .inr d =>
    if d = k then
      cl% (fun a b p q => pair
        (fst •ₐ (snd •ₐ a) •ₐ ofDim (w ≫ᵈ face k false) •ₐ ofDim (ins k) •ₐ p)
        (fst •ₐ (snd •ₐ b) •ₐ ofDim (w ≫ᵈ face k true) •ₐ ofDim (ins k) •ₐ q))
    else cl% (fun a b => snd •ₐ (snd •ₐ (prodCode •ₐ a •ₐ b)) •ₐ ofDim w •ₐ ofNat k)

def blendCode : Code := cl% (fun c a b => pair
  (cl% (fun u => bBase •ₐ c •ₐ u •ₐ a •ₐ b))
  (pair
    (cl% (fun u v => bAct •ₐ c •ₐ u •ₐ v •ₐ a •ₐ b))
    (cl% (fun u i => bGlue •ₐ c •ₐ u •ₐ i •ₐ a •ₐ b))))

private theorem blend_tr (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (c : Nat) : (blend c A B).Tr (blendCode •ₐ ofNat c •ₐ a •ₐ b) where
  pt := by
    intro u
    cases h : u c with
    | inl i =>
      rw [blend_real_inl A B h, blend_pt_inl A B h]
      cases i
      · simpa [baseCode,blendCode,bBase,h] using ha.tr.pt (ins c ≫ᵈ u)
      · simpa [baseCode,blendCode,bBase,h] using hb.tr.pt (ins c ≫ᵈ u)
    | inr d =>
      rw [blend_real_inr A B h, blend_pt_inr A B h]
      simpa [baseCode,blendCode,bBase,h] using (ha.prod hb).pack.tr.pt (ins c ≫ᵈ u)
  act := by
    intro u v x p hx
    cases h : u c with
    | inl i =>
      rw [blend_real_inl A B h] at hx
      rw [blend_act_inl A B h, blend_real_inl A B (comp_inl h v)]
      cases i
      · simpa [actCode,blendCode,bAct,h,comp_assoc] using ha.tr.act v hx
      · simpa [actCode,blendCode,bAct,h,comp_assoc] using hb.tr.act v hx
    | inr d =>
      rw [blend_real_inr A B h] at hx
      cases k : v d with
      | inr e =>
        rw [blend_act_inr A B h k, blend_real_inr A B ((comp_inr h v).trans k)]
        simpa [actCode,blendCode,bAct,h,k,comp_assoc] using (ha.prod hb).pack.tr.act v hx
      | inl i =>
        rw [blend_act_drop A B h k, blend_real_inl A B ((comp_inr h v).trans k)]
        have hw := (ma.prod mb).unpack_real hx
        cases i
        · simpa [actCode,blendCode,bAct,h,k,comp_assoc] using ha.tr.act v hw.1
        · simpa [actCode,blendCode,bAct,h,k,comp_assoc] using hb.tr.act v hw.2
  glue := by
    intro u k x y p q hx hy
    cases h : u c with
    | inl i =>
      rw [blend_real_inl A B (comp_inl h _), ← comp_assoc] at hx hy
      rw [blend_real_inl A B h, blend_glue_inl A B h]
      cases i
      · simpa [glueCode,blendCode,bGlue,h] using ha.tr.glue _ _ hx hy
      · simpa [glueCode,blendCode,bGlue,h] using hb.tr.glue _ _ hx hy
    | inr d =>
      rw [blend_real_inr A B h]
      rcases eq_or_skip k d with rfl | ⟨r,rfl⟩
      · rw [blend_real_inl A B (here h false), ← comp_assoc] at hx
        rw [blend_real_inl A B (here h true), ← comp_assoc] at hy
        rw [blend_glue_here A B h]
        have ex := ha.tr.act (ins d) hx
        have ey := hb.tr.act (ins d) hy
        rw [fixed h] at ex ey
        simpa [glueCode,actCode,blendCode,bGlue,h] using real_embed (prod_real ex ey)
      · rw [blend_real_inr A B (other h _), ← comp_assoc] at hx hy
        rw [blend_glue_other A B h (skip_ne _ _)]
        simpa [glueCode,blendCode,bGlue,h] using (ha.prod hb).pack.tr.glue _ _ hx hy

theorem Valid.blend (ha : A.Valid a) (hb : B.Valid b) (ma : A.Modest) (mb : B.Modest)
    (c : Nat) : (Fam.blend c A B).Valid (blendCode •ₐ ofNat c •ₐ a •ₐ b) where
  tr := blend_tr ha hb ma mb c
  laws := {
    id := fun _ _ h => blend_id ha hb h
    comp := fun _ v w _ h => blend_comp ha hb ma mb v w h
    pt := blend_pt ha hb ma mb c
    face := fun u k i _ _ hx hy => blend_face ha hb ma mb c u k i hx hy
    glue := fun u v k j h _ _ hx hy => blend_glue ha hb ma mb c u v k j h hx hy
  }

end FomegaCollapse.Fam
