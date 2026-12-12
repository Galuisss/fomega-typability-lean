import FomegaCollapse.Family
import FomegaCollapse.Track

namespace FomegaCollapse.Fam
open Code

variable {X Y : Type} {A : Fam X} {a : Code} {u v : Dim} {x y : X}

@[simp] theorem pull_real (A : Fam X) (u v : Dim) (x : X) (p : Code) :
    (A.pull u).real v x p ↔ A.real (u ≫ᵈ v) x p := Iff.rfl

@[simp] theorem pull_ok (A : Fam X) (u v : Dim) (x : X) :
    (A.pull u).ok v x ↔ A.ok (u ≫ᵈ v) x := Iff.rfl

@[simp] theorem pull_pt (A : Fam X) (u v : Dim) : (A.pull u).pt v = A.pt (u ≫ᵈ v) := rfl
@[simp] theorem pull_act (A : Fam X) (u v w : Dim) :
    (A.pull u).act v w = A.act (u ≫ᵈ v) w := rfl
@[simp] theorem pull_glue (A : Fam X) (u v : Dim) (c : Nat) :
    (A.pull u).glue v c = A.glue (u ≫ᵈ v) c := rfl

@[simp] theorem pull_id (A : Fam X) : A.pull Dim.id = A := by
  simp [pull]

theorem pull_comp (A : Fam X) (u v : Dim) : (A.pull u).pull v = A.pull (u ≫ᵈ v) := by
  simp only [pull, Dim.comp_assoc]

theorem Tr.pt_ok (h : A.Tr a) (u : Dim) : A.ok u (A.pt u) := ⟨_, h.pt u⟩

theorem Tr.act_ok (h : A.Tr a) (v : Dim) (hx : A.ok u x) :
    A.ok (u ≫ᵈ v) (A.act u v x) := by
  obtain ⟨_, r⟩ := hx
  exact ⟨_, h.act v r⟩

theorem Tr.glue_ok (h : A.Tr a) (u : Dim) (c : Nat)
    (hx : A.ok (u ≫ᵈ Dim.face c false) x) (hy : A.ok (u ≫ᵈ Dim.face c true) y) :
    A.ok u (A.glue u c x y) := by
  obtain ⟨_, rx⟩ := hx
  obtain ⟨_, ry⟩ := hy
  exact ⟨_, h.glue u c rx ry⟩

theorem Modest.pull (h : A.Modest) (u : Dim) : (A.pull u).Modest :=
  fun _ _ _ _ hx hy => h hx hy

theorem Laws.pull (h : A.Laws) (w : Dim) : (A.pull w).Laws where
  id := fun _ _ hx => h.id hx
  comp := by
    intro u v z x hx
    simpa only [pull_act, ← Dim.comp_assoc] using h.comp (u := w ≫ᵈ u) v z hx
  pt := by
    intro u v
    simp only [pull_act, pull_pt, h.pt, Dim.comp_assoc]
  face := by
    intro u c i x y hx hy
    simp only [pull_ok, ← Dim.comp_assoc] at hx hy
    exact h.face _ _ i hx hy
  glue := by
    intro u v c d e x y hx hy
    simp only [pull_ok, ← Dim.comp_assoc] at hx hy
    simpa only [pull_act, pull_glue, ← Dim.comp_assoc] using h.glue _ v c d e hx hy

def pullCode : Code :=
  cl% (fun a w => Code.pair
    (cl% (fun u => fst •ₐ a •ₐ (dimComp •ₐ w •ₐ u)))
    (Code.pair
      (cl% (fun u => fst •ₐ (snd •ₐ a) •ₐ (dimComp •ₐ w •ₐ u)))
      (cl% (fun u => snd •ₐ (snd •ₐ a) •ₐ (dimComp •ₐ w •ₐ u)))))

theorem Tr.pull (h : A.Tr a) (w : Dim) : (A.pull w).Tr (pullCode •ₐ a •ₐ ofDim w) where
  pt := by
    intro u
    simpa [baseCode, pullCode] using h.pt (w ≫ᵈ u)
  act := by
    intro u v x p hx
    simpa [actCode, pullCode, Dim.comp_assoc] using
      h.act (u := w ≫ᵈ u) v hx
  glue := by
    intro u c x y p q hx hy
    simp only [pull_real, ← Dim.comp_assoc] at hx hy
    simpa [glueCode, pullCode] using h.glue _ _ hx hy

theorem Valid.pull (h : A.Valid a) (w : Dim) :
    (A.pull w).Valid (pullCode •ₐ a •ₐ ofDim w) := ⟨h.laws.pull w, h.tr.pull w⟩

structure Dep (A : Fam X) (B : Dim → X → Fam Y) (b : Code) : Prop where
  valid ⦃u : Dim⦄ ⦃x : X⦄ ⦃p : Code⦄ : A.real u x p → (B u x).Valid (b •ₐ ofDim u •ₐ p)
  nat ⦃u : Dim⦄ (v : Dim) ⦃x : X⦄ : A.ok u x → B (u ≫ᵈ v) (A.act u v x) = (B u x).pull v

end FomegaCollapse.Fam
