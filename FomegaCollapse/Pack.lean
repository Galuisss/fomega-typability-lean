import FomegaCollapse.Family

namespace FomegaCollapse.Fam

variable {X : Type} {A : Fam X} {u : Dim} {x y : X} {p : Point} {a c : Code}

/-- Components of the relation of sharing a realizer in one fiber. -/
inductive Link (R : X → Code → Prop) : X → X → Prop where
  | refl (x : X) : Link R x x
  | step {x y z : X} {c : Code} : Link R x y → R y c → R z c → Link R x z

variable {R : X → Code → Prop} {z : X}

theorem Link.trans (h : Link R x y) (k : Link R y z) : Link R x z := by
  induction k with
  | refl => exact h
  | step _ h₁ h₂ ih => exact .step ih h₁ h₂

theorem Link.symm (h : Link R x y) : Link R y x := by
  induction h with
  | refl => exact .refl _
  | step _ h₁ h₂ ih => exact (Link.step (.refl _) h₂ h₁).trans ih

def embed (A : Fam X) (u : Dim) (x : X) : Point :=
  fun c => ∃ y, Link (A.real u) x y ∧ A.real u y c

/-- The choice is only used to define operations. On valid points the results
    after embedding are independent of the representative. -/
noncomputable def unpack (A : Fam X) (u : Dim) (p : Point) : X := by
  classical
  exact if h : ∃ x, A.ok u x ∧ A.embed u x = p then h.choose else A.pt u

noncomputable def pack (A : Fam X) : Fam Point where
  real u p c := ∃ x, A.real u x c ∧ A.embed u x = p
  pt u := A.embed u (A.pt u)
  act u v p := A.embed (u ≫ᵈ v) (A.act u v (A.unpack u p))
  glue u i p q := A.embed u (A.glue u i
    (A.unpack (u ≫ᵈ Dim.face i false) p) (A.unpack (u ≫ᵈ Dim.face i true) q))

theorem pack_real (A : Fam X) (u : Dim) (p : Point) (c : Code) :
    A.pack.real u p c ↔ ∃ x, A.real u x c ∧ A.embed u x = p := Iff.rfl

@[simp] theorem pack_pt (A : Fam X) (u : Dim) :
    A.pack.pt u = A.embed u (A.pt u) := rfl

@[simp] theorem embed_pull (A : Fam X) (u v : Dim) (x : X) :
    (A.pull u).embed v x = A.embed (u ≫ᵈ v) x := rfl

@[simp] theorem unpack_pull (A : Fam X) (u v : Dim) (p : Point) :
    (A.pull u).unpack v p = A.unpack (u ≫ᵈ v) p := rfl

@[simp] theorem pack_pull (A : Fam X) (u : Dim) :
    (A.pull u).pack = A.pack.pull u := by
  unfold pack
  simp only [pull, Dim.comp_assoc]
  rfl

theorem Link.eq_embed (h : Link (A.real u) x y) : A.embed u x = A.embed u y := by
  funext c
  apply propext
  constructor
  · rintro ⟨z,hz,k⟩
    exact ⟨z,h.symm.trans hz,k⟩
  · rintro ⟨z,hz,k⟩
    exact ⟨z,h.trans hz,k⟩

theorem embed_shared (ha : A.real u x a) (hb : A.real u y a) :
    A.embed u x = A.embed u y :=
  (Link.step (.refl _) ha hb).eq_embed

theorem real_embed (h : A.real u x a) : A.pack.real u (A.embed u x) a := ⟨_,h,rfl⟩

theorem ok_embed (h : A.ok u x) : A.pack.ok u (A.embed u x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,real_embed ha⟩

theorem link_of_embed_eq (hx : A.ok u x) (h : A.embed u x = A.embed u y) :
    Link (A.real u) x y := by
  obtain ⟨a,ha⟩ := hx
  have mem : A.embed u x a := ⟨x, .refl _, ha⟩
  rw [h] at mem
  obtain ⟨z,hz,k⟩ := mem
  exact (hz.step k ha).symm

theorem embed_eq {Y : Sort _} (A : Fam X) (f : X → Y)
    (hf : ∀ ⦃x y c⦄, A.real u x c → A.real u y c → f x = f y)
    (hx : A.ok u x) (h : A.embed u x = A.embed u y) : f x = f y := by
  have e := link_of_embed_eq hx h
  clear h
  induction e with
  | refl => rfl
  | step _ h₁ h₂ ih => exact ih.trans (hf h₁ h₂)

theorem pack_modest (A : Fam X) : A.pack.Modest := by
  rintro u _ _ c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact embed_shared hx hy

theorem unpack_spec (A : Fam X) (hp : A.pack.ok u p) :
    A.ok u (A.unpack u p) ∧ A.embed u (A.unpack u p) = p := by
  obtain ⟨a,x,hx,e⟩ := hp
  have h : ∃ y, A.ok u y ∧ A.embed u y = p := ⟨x,⟨a,hx⟩,e⟩
  unfold unpack
  rw [dite_eq_left h]
  exact h.choose_spec

theorem embed_unpack (A : Fam X) (hp : A.pack.ok u p) :
    A.embed u (A.unpack u p) = p := (A.unpack_spec hp).2

theorem unpack_ok (A : Fam X) (hp : A.pack.ok u p) :
    A.ok u (A.unpack u p) := (A.unpack_spec hp).1

theorem Modest.unpack_embed (hm : A.Modest) (hx : A.ok u x) :
    A.unpack u (A.embed u x) = x :=
  (A.embed_eq (fun x => x) (fun _ _ _ h g => hm h g) hx
    (A.embed_unpack (ok_embed hx)).symm).symm

theorem Modest.unpack_real (hm : A.Modest) (h : A.pack.real u p c) :
    A.real u (A.unpack u p) c := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [hm.unpack_embed ⟨_,hx⟩]
  exact hx

theorem Valid.act_embed (ha : A.Valid a) (v : Dim) (hx : A.ok u x) :
    A.pack.act u v (A.embed u x) = A.embed (u ≫ᵈ v) (A.act u v x) :=
  A.embed_eq (fun p => A.embed (u ≫ᵈ v) (A.act u v p))
    (fun _ _ _ h k => embed_shared (ha.tr.act v h) (ha.tr.act v k))
    (A.unpack_ok (ok_embed hx)) (A.embed_unpack (ok_embed hx))

theorem Valid.glue_embed (ha : A.Valid a) (u : Dim) (i : Nat)
    (hx : A.ok (u ≫ᵈ Dim.face i false) x) (hy : A.ok (u ≫ᵈ Dim.face i true) y) :
    A.pack.glue u i (A.embed (u ≫ᵈ Dim.face i false) x) (A.embed (u ≫ᵈ Dim.face i true) y)
      = A.embed u (A.glue u i x y) := by
  have lx := A.unpack_ok (ok_embed hx)
  have ly := A.unpack_ok (ok_embed hy)
  obtain ⟨_,hl⟩ := ly
  obtain ⟨_,hr⟩ := hx
  refine Eq.trans (A.embed_eq (fun p => A.embed u (A.glue u i p _))
    (fun _ _ _ h k => embed_shared (ha.tr.glue u i h hl) (ha.tr.glue u i k hl))
    lx (A.embed_unpack (ok_embed ⟨_,hr⟩))) ?_
  exact A.embed_eq (fun q => A.embed u (A.glue u i x q))
    (fun _ _ _ h k => embed_shared (ha.tr.glue u i hr h) (ha.tr.glue u i hr k))
    (A.unpack_ok (ok_embed hy)) (A.embed_unpack (ok_embed hy))

theorem Valid.pack (ha : A.Valid a) : A.pack.Valid a where
  tr := {
    pt := fun u => real_embed (ha.tr.pt u)
    act := by
      rintro u v _ _ ⟨x,hx,rfl⟩
      rw [ha.act_embed v ⟨_,hx⟩]
      exact real_embed (ha.tr.act v hx)
    glue := by
      rintro u i _ _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      rw [ha.glue_embed u i ⟨_,hx⟩ ⟨_,hy⟩]
      exact real_embed (ha.tr.glue u i hx hy)
  }
  laws := {
    id := by
      rintro u _ ⟨_,x,hx,rfl⟩
      rw [ha.act_embed _ ⟨_,hx⟩, ha.laws.id ⟨_,hx⟩, Dim.comp_id]
    comp := by
      rintro u v w _ ⟨_,x,hx,rfl⟩
      rw [ha.act_embed _ ⟨_,hx⟩, ha.act_embed _ ⟨_,ha.tr.act v hx⟩,
          ha.act_embed _ ⟨_,hx⟩, ha.laws.comp v w ⟨_,hx⟩, Dim.comp_assoc]
    pt := by
      intro u v
      rw [pack_pt, ha.act_embed _ ⟨_,ha.tr.pt u⟩, ha.laws.pt, pack_pt]
    face := by
      rintro u i b _ _ ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
      rw [ha.glue_embed u i ⟨_,hx⟩ ⟨_,hy⟩, ha.act_embed _ ⟨_,ha.tr.glue _ _ hx hy⟩,
          ha.laws.face u i b ⟨_,hx⟩ ⟨_,hy⟩]
      cases b <;> rfl
    glue := by
      rintro u v i j h _ _ ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
      rw [ha.glue_embed u i ⟨_,hx⟩ ⟨_,hy⟩, ha.act_embed _ ⟨_,ha.tr.glue _ _ hx hy⟩,
          ha.laws.glue u v i j h ⟨_,hx⟩ ⟨_,hy⟩, ha.act_embed _ ⟨_,hx⟩, ha.act_embed _ ⟨_,hy⟩]
      have rx := ha.tr.act (Dim.cut v i j) hx
      have ry := ha.tr.act (Dim.cut v i j) hy
      simp only [Dim.comp_assoc, Dim.face_cut h] at rx ry ⊢
      apply Eq.symm
      rw [← Dim.comp_assoc u v (Dim.face j false), ← Dim.comp_assoc u v (Dim.face j true)]
      apply ha.glue_embed
      · rw [Dim.comp_assoc]
        exact ⟨_,rx⟩
      · rw [Dim.comp_assoc]
        exact ⟨_,ry⟩
  }

end FomegaCollapse.Fam
