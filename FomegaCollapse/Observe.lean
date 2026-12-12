import FomegaCollapse.Form
import FomegaCollapse.Target

/-! Observation commutes with reindexing. Block opening turns a conjunction
of challenges, or a hidden challenge, back into the required judgment. -/

namespace FomegaCollapse.Form
open Code Dim
variable {A : Form} {a : Code} {u : Dim} {x y z : Point} {p q : Code}

def observeCode := cl% (fun a u p q => treeBlk •ₐ
  (snd •ₐ (snd •ₐ a) •ₐ (dimComp •ₐ u •ₐ ofDim wk)
    •ₐ (fst •ₐ (snd •ₐ (fst •ₐ a)) •ₐ u •ₐ ofDim wk •ₐ p) •ₐ q))

theorem Real.observe_real (h : A.Real a) (hx : A.pos.real u x p) (hy : A.neg.real u y q) :
    observeCode •ₐ a •ₐ ofDim u •ₐ p •ₐ q = ofTree (A.observe u x y) := by
  have e := h.read (h.pos.tr.act wk hx) hy
  simpa [observeCode, observe, pc, rc, Fam.actCode] using congrArg (fun k => treeBlk •ₐ k) e

theorem Real.observe_nat (h : A.Real a) (v : Dim) (hx : A.pos.ok u x) (hy : A.neg.ok u y) :
    (A.observe u x y).act v =
      A.observe (u ≫ᵈ v) (A.pos.act u v x) (A.neg.act u v y) := by
  rw [observe, Tree.act_blk, h.nat _ (h.pos.tr.act_ok wk hx) hy,
    h.pos.laws.comp _ _ hx, wk_lift, ← h.pos.laws.comp _ _ hx,
    comp_assoc u wk, wk_lift, ← comp_assoc]
  rfl

theorem Real.observe_raise (h : A.Real a) (hx : A.pos.ok u x) (hy : A.core.ok u y) :
    A.observe u x (A.core.raiseN u y) = .blk ((A.read u x y).act wk) := by
  rw [h.nat _ hx hy]; rfl

theorem Real.observe_join (h : A.Real a) (i : Bool) (hx : A.pos.ok u x)
    (hy : A.neg.ok u y) (hz : A.neg.ok u z) :
    Tree.blk ((A.read (u ≫ᵈ wk) (A.pos.act u wk x) (A.core.joinN u y z)).act (cutSlot i)) =
      A.observe u x (if i then z else y) := by
  rw [h.nat _ (h.pos.tr.act_ok wk hx) (h.core.joinN_ok hy hz), h.pos.laws.comp _ _ hx,
    h.core.joinN_cutSlot i hy hz, comp_assoc, wk_cutSlot]
  rfl

theorem Real.observe_hide (h : A.Real a) (hx : A.pos.ok u x) (hy : A.neg.ok (u ≫ᵈ wk) y) :
    Tree.blk ((A.read (u ≫ᵈ wk) (A.pos.act u wk x) (A.core.hideN u y)).act unhide) =
      A.observe (u ≫ᵈ wk) (A.pos.act u wk x) y := by
  rw [h.nat _ (h.pos.tr.act_ok wk hx) (h.core.hideN_ok hy), h.pos.laws.comp _ _ hx,
    h.core.hideN_unhide hy, comp_assoc, wk_unhide, ← comp_assoc, ← h.pos.laws.comp _ _ hx]
  rfl

variable {Γ : List Tree} {t : Tm}

theorem Real.good_raise (h : A.Real a) (hx : A.pos.ok u x) (hy : A.core.ok u y)
    (g : Good Γ t (A.observe u x (A.core.raiseN u y))) :
    Good Γ t (A.read u x y) := by
  rw [h.observe_raise hx hy] at g
  exact g.vac

theorem Real.good_join (h : A.Real a) (i : Bool) (hx : A.pos.ok u x)
    (hy : A.neg.ok u y) (hz : A.neg.ok u z)
    (g : Good Γ t (A.observe u x (A.core.joinN u y z))) :
    Good Γ t (A.observe u x (if i then z else y)) := by
  rw [← h.observe_join i hx hy hz]
  exact g.join i

theorem Real.good_hide (h : A.Real a) (hx : A.pos.ok u x) (hy : A.neg.ok (u ≫ᵈ wk) y)
    (g : Good Γ t (A.observe u x (A.core.hideN u y))) :
    Good (Γ.map (·.act wk)) t (A.observe (u ≫ᵈ wk) (A.pos.act u wk x) y) := by
  rw [← h.observe_hide hx hy]
  exact g.hide

end FomegaCollapse.Form
