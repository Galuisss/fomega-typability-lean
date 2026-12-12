import FomegaCollapse.FamTools

namespace FomegaCollapse.Fam
open Code

variable {X Y : Type} {A : Fam X} {B : Fam Y} {a b : Code}
def prod (A : Fam X) (B : Fam Y) : Fam (X × Y) where
  real u x p := A.real u x.1 (fst •ₐ p) ∧ B.real u x.2 (snd •ₐ p)
  pt u := (A.pt u, B.pt u)
  act u v x := (A.act u v x.1, B.act u v x.2)
  glue u c x y := (A.glue u c x.1 y.1, B.glue u c x.2 y.2)

@[simp] theorem prod_pull (A : Fam X) (B : Fam Y) (u : Dim) :
    (A.pull u).prod (B.pull u) = (A.prod B).pull u := rfl

theorem prod_real {u : Dim} {x : X} {y : Y} {p q : Code}
    (hx : A.real u x p) (hy : B.real u y q) :
    (A.prod B).real u (x,y) (pair p q) := by simpa [prod] using And.intro hx hy

@[simp] theorem prod_ok (A : Fam X) (B : Fam Y) (u : Dim) (x : X × Y) :
    (A.prod B).ok u x ↔ A.ok u x.1 ∧ B.ok u x.2 := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨_,h⟩,⟨_,g⟩⟩
    exact ⟨_,prod_real h g⟩

theorem Modest.prod (ha : A.Modest) (hb : B.Modest) : (A.prod B).Modest :=
  fun _ _ _ _ h k => Prod.ext (ha h.1 k.1) (hb h.2 k.2)

theorem Laws.prod (ha : A.Laws) (hb : B.Laws) : (A.prod B).Laws where
  id := by
    intro u x hx
    rw [prod_ok] at hx
    exact Prod.ext (ha.id hx.1) (hb.id hx.2)
  comp := by
    intro u v w x hx
    rw [prod_ok] at hx
    exact Prod.ext (ha.comp v w hx.1) (hb.comp v w hx.2)
  pt u v := Prod.ext (ha.pt u v) (hb.pt u v)
  face := by
    intro u c i x y hx hy
    rw [prod_ok] at hx hy
    cases i <;> exact Prod.ext (ha.face u c _ hx.1 hy.1) (hb.face u c _ hx.2 hy.2)
  glue := by
    intro u v c d e x y hx hy
    rw [prod_ok] at hx hy
    exact Prod.ext (ha.glue u v c d e hx.1 hy.1) (hb.glue u v c d e hx.2 hy.2)

def prodCode : Code :=
  cl% (fun a b => pair
    (cl% (fun u => pair (fst •ₐ a •ₐ u) (fst •ₐ b •ₐ u)))
    (pair
      (cl% (fun u v p => pair
        (fst •ₐ (snd •ₐ a) •ₐ u •ₐ v •ₐ (fst •ₐ p))
        (fst •ₐ (snd •ₐ b) •ₐ u •ₐ v •ₐ (snd •ₐ p))))
      (cl% (fun u c p q => pair
        (snd •ₐ (snd •ₐ a) •ₐ u •ₐ c •ₐ (fst •ₐ p) •ₐ (fst •ₐ q))
        (snd •ₐ (snd •ₐ b) •ₐ u •ₐ c •ₐ (snd •ₐ p) •ₐ (snd •ₐ q))))))

theorem Tr.prod (ha : A.Tr a) (hb : B.Tr b) : (A.prod B).Tr (prodCode •ₐ a •ₐ b) where
  pt := by
    intro u
    simpa [Fam.prod,prodCode,baseCode] using prod_real (ha.pt u) (hb.pt u)
  act := by
    intro u v x p hx
    simpa [Fam.prod,prodCode,actCode] using prod_real (ha.act v hx.1) (hb.act v hx.2)
  glue := by
    intro u c x y p q hx hy
    simpa [Fam.prod,prodCode,glueCode] using prod_real (ha.glue u c hx.1 hy.1) (hb.glue u c hx.2 hy.2)

theorem Valid.prod (ha : A.Valid a) (hb : B.Valid b) :
    (A.prod B).Valid (prodCode •ₐ a •ₐ b) :=
  ⟨ha.laws.prod hb.laws, ha.tr.prod hb.tr⟩

end FomegaCollapse.Fam
