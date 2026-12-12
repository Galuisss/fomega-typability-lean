import FomegaCollapse.FamTools

/-! Challenges carry a private block. Its odd coordinates can be used for
gluing, or to hide a second block introduced by an abstraction. -/

namespace FomegaCollapse.Fam

open Dim Code
variable {X : Type} {A : Fam X} {a : Code}

/-- Transport a point on the external face to the face after extending. -/
private def onFace (A : Fam X) (u : Dim) (c : Nat) (i : Bool) (x : X) : X :=
  A.act ((u ≫ᵈ face c i) ≫ᵈ wk) (liftSlot c) x

def neg (A : Fam X) : Fam X where
  real u := A.real (u ≫ᵈ wk)
  pt u := A.pt (u ≫ᵈ wk)
  act u v := A.act (u ≫ᵈ wk) (lift v)
  glue u c x y := A.glue (u ≫ᵈ wk) (2*c) (onFace A u c false x) (onFace A u c true y)

theorem neg_pull (A : Fam X) (u : Dim) : (A.pull u).neg = A.neg.pull u := by
  simp [pull, neg, onFace, comp_assoc]

theorem Modest.neg (h : A.Modest) : A.neg.Modest := fun _ _ _ _ hx hy => h hx hy

def raiseN (A : Fam X) (u : Dim) (x : X) := A.act u wk x

def joinN (A : Fam X) (u : Dim) (x y : X) :=
  A.glue (u ≫ᵈ wk) 1 (A.act (u ≫ᵈ wk) oneSlot x) (A.act (u ≫ᵈ wk) oneSlot y)

def hideN (A : Fam X) (u : Dim) (x : X) := A.act (u ≫ᵈ wk ≫ᵈ wk) hide x

theorem raiseN_pull (A : Fam X) (u v : Dim) (x : X) :
    (A.pull u).raiseN v x = A.raiseN (u ≫ᵈ v) x := rfl

theorem joinN_pull (A : Fam X) (u v : Dim) (x y : X) :
    (A.pull u).joinN v x y = A.joinN (u ≫ᵈ v) x y := by
  simp [joinN, pull, comp_assoc]

theorem hideN_pull (A : Fam X) (u v : Dim) (x : X) :
    (A.pull u).hideN v x = A.hideN (u ≫ᵈ v) x := by
  simp [hideN, pull, comp_assoc]

private def wkCode := onDim fun u => ofDim (u ≫ᵈ wk)
private def faceBaseCode (i : Bool) :=
  onDim fun u => onNat fun c => ofDim (u ≫ᵈ face c i ≫ᵈ wk)

private def negPtCode := cl% (fun a u => fst •ₐ a •ₐ (wkCode •ₐ u))
private def negActCode := cl% (fun a u v x =>
  fst •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ u) •ₐ (dimLift •ₐ v) •ₐ x)

private def negFaceCode (i : Bool) := cl% (fun a u c x =>
  fst •ₐ (snd •ₐ a) •ₐ (faceBaseCode i •ₐ u •ₐ c) •ₐ
    ((onNat fun n => ofDim (liftSlot n)) •ₐ c) •ₐ x)

private def negGlueCode := cl% (fun a u c x y =>
  snd •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ u) •ₐ ((onNat fun n => ofNat (2*n)) •ₐ c) •ₐ
    (negFaceCode false •ₐ a •ₐ u •ₐ c •ₐ x) •ₐ (negFaceCode true •ₐ a •ₐ u •ₐ c •ₐ y))

def negCode := cl% (fun a =>
  pair (negPtCode •ₐ a) (pair (negActCode •ₐ a) (negGlueCode •ₐ a)))

def raiseNCode := cl% (fun a u x =>
  fst •ₐ (snd •ₐ a) •ₐ u •ₐ ofDim wk •ₐ x)

def joinNCode := cl% (fun a u x y =>
  snd •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ u) •ₐ ofNat 1 •ₐ
    (fst •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ u) •ₐ ofDim oneSlot •ₐ x) •ₐ
    (fst •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ u) •ₐ ofDim oneSlot •ₐ y))

def hideNCode := cl% (fun a u x =>
  fst •ₐ (snd •ₐ a) •ₐ (wkCode •ₐ (wkCode •ₐ u)) •ₐ ofDim hide •ₐ x)

private theorem wk_eq (u v : Dim) :
    u ≫ᵈ wk ≫ᵈ lift v = u ≫ᵈ v ≫ᵈ wk := by rw [comp_assoc, wk_lift, comp_assoc]

private theorem wk_face_eq (u : Dim) (c : Nat) (i : Bool) :
    u ≫ᵈ face c i ≫ᵈ wk ≫ᵈ liftSlot c = u ≫ᵈ wk ≫ᵈ face (2*c) i := by
  rw [comp_assoc u wk, wk_face_liftSlot]
  simp only [comp_assoc]

private theorem onFaceReal (h : A.Tr a) {u : Dim} {c : Nat} {i : Bool} {x : X} {p : Code}
    (hx : A.neg.real (u ≫ᵈ face c i) x p) :
    A.real (u ≫ᵈ wk ≫ᵈ face (2*c) i) (onFace A u c i x)
      (actCode a •ₐ ofDim (u ≫ᵈ face c i ≫ᵈ wk) •ₐ ofDim (liftSlot c) •ₐ p) := by
  rw [← wk_face_eq]
  exact h.act _ hx

theorem Tr.neg (h : A.Tr a) : A.neg.Tr (negCode •ₐ a) where
  pt u := by
    change A.real _ _ (baseCode _ •ₐ ofDim u)
    simp only [baseCode, negCode, negPtCode, wkCode, S_app, B_app, C_app, I_app,
      mk_app, fst_pair, onDim_app]
    exact h.pt _
  act u v x p hx := by
    change A.real (u ≫ᵈ v ≫ᵈ wk) _ (actCode _ •ₐ ofDim u •ₐ ofDim v •ₐ p)
    rw [← wk_eq]
    simp [actCode, negCode, negActCode, wkCode]
    exact h.act _ hx
  glue u c x y p q hx hy := by
    change A.real _ _ (glueCode _ •ₐ ofDim u •ₐ ofNat c •ₐ p •ₐ q)
    simp [glueCode, negCode, negGlueCode, negFaceCode, wkCode, faceBaseCode]
    exact h.glue _ _ (onFaceReal h hx) (onFaceReal h hy)

private theorem onFaceOK (h : A.Tr a) {u : Dim} {c : Nat} {i : Bool} {x : X}
    (hx : A.neg.ok (u ≫ᵈ face c i) x) :
    A.ok (u ≫ᵈ wk ≫ᵈ face (2*c) i) (onFace A u c i x) := by
  obtain ⟨_,hx⟩ := hx
  exact ⟨_,onFaceReal h hx⟩

private theorem undoFace (h : A.Laws) {u : Dim} {c : Nat} {i : Bool} {x : X}
    (hx : A.neg.ok (u ≫ᵈ face c i) x) :
    A.act (u ≫ᵈ wk ≫ᵈ face (2*c) i) (unliftSlot c) (onFace A u c i x) = x := by
  rw [onFace, ← wk_face_eq, h.comp _ _ hx, liftSlot_unliftSlot]
  exact h.id hx

private theorem onFaceAct (h : A.Laws) {u v : Dim} {c d : Nat} (e : v c = .inr d)
    {i : Bool} {x : X} (hx : A.neg.ok (u ≫ᵈ face c i) x) :
    A.act (u ≫ᵈ wk ≫ᵈ face (2*c) i) (cut (lift v) (2*c) (2*d)) (onFace A u c i x) =
      onFace A (u ≫ᵈ v) d i (A.neg.act (u ≫ᵈ face c i) (cut v c d) x) := by
  change A.ok (u ≫ᵈ face c i ≫ᵈ wk) x at hx
  unfold onFace
  rw [← wk_face_eq, h.comp _ _ hx, liftSlot_cut e, comp_assoc u v, ← face_cut e, ← comp_assoc]
  rw [← h.comp _ _ hx, wk_eq]
  rfl

theorem Valid.neg (h : A.Valid a) : A.neg.Valid (negCode •ₐ a) := by
  refine ⟨?_, h.tr.neg⟩
  constructor
  · intro u x hx
    change A.act _ (lift Dim.id) _ = _
    rw [lift_id]
    exact h.laws.id hx
  · intro u v w x hx
    change A.ok (u ≫ᵈ wk) x at hx
    simp only [Fam.neg, ← wk_eq, h.laws.comp _ _ hx, lift_comp]
  · intro u v
    simp only [Fam.neg, h.laws.pt, wk_eq]
  · intro u c i x y hx hy
    have ex := onFaceOK h.tr hx
    have ey := onFaceOK h.tr hy
    have g := h.tr.glue_ok _ _ ex ey
    change A.act _ (lift _) (A.glue _ _ _ _) = _
    rw [← face_unliftSlot, ← h.laws.comp _ _ g, h.laws.face _ _ _ ex ey]
    cases i
    · exact undoFace h.laws hx
    · exact undoFace h.laws hy
  · intro u v c d e x y hx hy
    have ex := onFaceOK h.tr hx
    have ey := onFaceOK h.tr hy
    change A.act _ (lift v) (A.glue _ _ _ _) = A.glue _ _ _ _
    rw [h.laws.glue _ _ _ _ (lift_inr e) ex ey,
        onFaceAct h.laws e hx, onFaceAct h.laws e hy, wk_eq]

variable {u : Dim} {x y : X} {p q : Code}

theorem Valid.raiseN_real (h : A.Valid a) (hx : A.real u x p) :
    A.neg.real u (A.raiseN u x) (raiseNCode •ₐ a •ₐ ofDim u •ₐ p) := by
  simp [raiseNCode]
  exact h.tr.act wk hx

theorem Valid.raiseN_ok (h : A.Valid a) (hx : A.ok u x) :
    A.neg.ok u (A.raiseN u x) := h.tr.act_ok wk hx

theorem Valid.raiseN_act (h : A.Valid a) (v : Dim) (hx : A.ok u x) :
    A.neg.act u v (A.raiseN u x) = A.raiseN (u ≫ᵈ v) (A.act u v x) := by
  simp only [Fam.neg, raiseN, h.laws.comp _ _ hx, wk_lift]

private theorem join_eq (u : Dim) (i : Bool) :
    u ≫ᵈ wk ≫ᵈ oneSlot = u ≫ᵈ wk ≫ᵈ face 1 i := by
  rw [comp_assoc, comp_assoc, wk_face_oneSlot]

private theorem joinFaceReal (h : A.Tr a) (i : Bool) (hx : A.neg.real u x p) :
    A.real (u ≫ᵈ wk ≫ᵈ face 1 i) (A.act (u ≫ᵈ wk) oneSlot x)
      (actCode a •ₐ ofDim (u ≫ᵈ wk) •ₐ ofDim oneSlot •ₐ p) := by
  rw [← join_eq]
  exact h.act _ hx

private theorem joinFaceOK (h : A.Tr a) (i : Bool) (hx : A.neg.ok u x) :
    A.ok (u ≫ᵈ wk ≫ᵈ face 1 i) (A.act (u ≫ᵈ wk) oneSlot x) := by
  rw [← join_eq]
  exact h.act_ok _ hx

theorem Valid.joinN_real (h : A.Valid a) (hx : A.neg.real u x p) (hy : A.neg.real u y q) :
    A.neg.real u (A.joinN u x y) (joinNCode •ₐ a •ₐ ofDim u •ₐ p •ₐ q) := by
  simp [joinNCode, wkCode]
  exact h.tr.glue _ _ (joinFaceReal h.tr false hx) (joinFaceReal h.tr true hy)

theorem Valid.joinN_ok (h : A.Valid a) (hx : A.neg.ok u x) (hy : A.neg.ok u y) :
    A.neg.ok u (A.joinN u x y) := by
  exact h.tr.glue_ok _ _ (joinFaceOK h.tr false hx) (joinFaceOK h.tr true hy)

private theorem joinFaceAct (h : A.Laws) (v : Dim) (i : Bool) (hx : A.neg.ok u x) :
    A.act (u ≫ᵈ wk ≫ᵈ face 1 i) (cut (lift v) 1 1) (A.act (u ≫ᵈ wk) oneSlot x) =
      A.act (u ≫ᵈ v ≫ᵈ wk) oneSlot (A.neg.act u v x) := by
  change A.ok (u ≫ᵈ wk) x at hx
  rw [← join_eq, h.comp _ _ hx, oneSlot_cut, ← h.comp _ _ hx, wk_eq]
  rfl

theorem Valid.joinN_act (h : A.Valid a) (v : Dim) (hx : A.neg.ok u x) (hy : A.neg.ok u y) :
    A.neg.act u v (A.joinN u x y) =
      A.joinN (u ≫ᵈ v) (A.neg.act u v x) (A.neg.act u v y) := by
  have ex := joinFaceOK h.tr false hx
  have ey := joinFaceOK h.tr true hy
  change A.act (u ≫ᵈ wk) (lift v) _ = _
  rw [joinN, h.laws.glue _ _ _ _ (lift_one v) ex ey,
      joinFaceAct h.laws v false hx, joinFaceAct h.laws v true hy, wk_eq]
  rfl

theorem Valid.joinN_cutSlot (h : A.Valid a) (i : Bool)
    (hx : A.neg.ok u x) (hy : A.neg.ok u y) :
    A.act (u ≫ᵈ wk) (cutSlot i) (A.joinN u x y) = (if i then y else x) := by
  have ex := joinFaceOK h.tr false hx
  have ey := joinFaceOK h.tr true hy
  have g := h.tr.glue_ok _ _ ex ey
  rw [joinN, ← face_unoneSlot, ← h.laws.comp _ _ g, h.laws.face _ _ _ ex ey]
  change A.ok (u ≫ᵈ wk) x at hx
  change A.ok (u ≫ᵈ wk) y at hy
  rw [← join_eq]
  cases i
  · simp only [Bool.false_eq_true, _root_.ite_false, h.laws.comp _ _ hx, oneSlot_unoneSlot, h.laws.id hx]
  · simp only [_root_.ite_true, h.laws.comp _ _ hy, oneSlot_unoneSlot, h.laws.id hy]

private theorem hide_eq (u : Dim) : u ≫ᵈ wk ≫ᵈ wk ≫ᵈ hide = u ≫ᵈ wk := by
  rw [comp_assoc u wk, comp_assoc u, wk_wk_hide]

theorem Valid.hideN_real (h : A.Valid a) (hx : A.neg.real (u ≫ᵈ wk) x p) :
    A.neg.real u (A.hideN u x) (hideNCode •ₐ a •ₐ ofDim u •ₐ p) := by
  change A.real (u ≫ᵈ wk ≫ᵈ wk) x p at hx
  simpa [Fam.neg, hideN, hideNCode, wkCode, hide_eq, actCode] using h.tr.act hide hx

theorem Valid.hideN_ok (h : A.Valid a) (hx : A.neg.ok (u ≫ᵈ wk) x) :
    A.neg.ok u (A.hideN u x) := by
  obtain ⟨_,hx⟩ := hx
  exact ⟨_,h.hideN_real hx⟩

theorem Valid.hideN_act (h : A.Valid a) (v : Dim) (hx : A.neg.ok (u ≫ᵈ wk) x) :
    A.neg.act u v (A.hideN u x) = A.hideN (u ≫ᵈ v) (A.neg.act (u ≫ᵈ wk) (lift v) x) := by
  change A.ok (u ≫ᵈ wk ≫ᵈ wk) x at hx
  have e := h.laws.comp hide (lift v) hx
  rw [hide_eq, ← lift_lift_hide, ← h.laws.comp _ _ hx, wk_eq, wk_eq] at e
  exact e

theorem Valid.hideN_unhide (h : A.Valid a) (hx : A.neg.ok (u ≫ᵈ wk) x) :
    A.act (u ≫ᵈ wk) unhide (A.hideN u x) = x := by
  change A.ok (u ≫ᵈ wk ≫ᵈ wk) x at hx
  have e := h.laws.comp hide unhide hx
  rw [hide_eq, hide_unhide] at e
  exact e.trans (h.laws.id hx)

end FomegaCollapse.Fam
