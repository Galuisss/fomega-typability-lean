import FomegaCollapse.Track

namespace FomegaCollapse

abbrev Point := Code → Prop

structure Fam (X : Type) where
  real : Dim → X → Code → Prop
  pt : Dim → X
  act : Dim → Dim → X → X
  glue : Dim → Nat → X → X → X

namespace Fam
variable {X Y : Type}
def pull (A : Fam X) (u : Dim) : Fam X where
  real v := A.real (u ≫ᵈ v)
  pt v := A.pt (u ≫ᵈ v)
  act v := A.act (u ≫ᵈ v)
  glue v := A.glue (u ≫ᵈ v)

def ok (A : Fam X) (u : Dim) (x : X) : Prop := ∃ a, A.real u x a

def Modest (A : Fam X) : Prop :=
  ∀ ⦃u x y a⦄, A.real u x a → A.real u y a → x = y

def baseCode (a : Code) := Code.fst •ₐ a
def actCode (a : Code) := Code.fst •ₐ (Code.snd •ₐ a)
def glueCode (a : Code) := Code.snd •ₐ (Code.snd •ₐ a)

structure Tr (A : Fam X) (a : Code) : Prop where
  pt (u : Dim) : A.real u (A.pt u) (baseCode a •ₐ Code.ofDim u)
  act ⦃u : Dim⦄ (v : Dim) ⦃x : X⦄ ⦃p : Code⦄ : A.real u x p →
    A.real (u ≫ᵈ v) (A.act u v x)
      (actCode a •ₐ Code.ofDim u •ₐ Code.ofDim v •ₐ p)
  glue (u : Dim) (c : Nat) ⦃x y : X⦄ ⦃p q : Code⦄ :
    A.real (u ≫ᵈ Dim.face c false) x p → A.real (u ≫ᵈ Dim.face c true) y q →
    A.real u (A.glue u c x y) (glueCode a •ₐ Code.ofDim u •ₐ Code.ofNat c •ₐ p •ₐ q)

structure Laws (A : Fam X) : Prop where
  id ⦃u : Dim⦄ ⦃x : X⦄ : A.ok u x → A.act u Dim.id x = x
  comp ⦃u : Dim⦄ (v w : Dim) ⦃x : X⦄ : A.ok u x →
    A.act (u ≫ᵈ v) w (A.act u v x) = A.act u (v ≫ᵈ w) x
  pt (u v : Dim) : A.act u v (A.pt u) = A.pt (u ≫ᵈ v)
  face (u : Dim) (c : Nat) (i : Bool) ⦃x y : X⦄ :
    A.ok (u ≫ᵈ Dim.face c false) x → A.ok (u ≫ᵈ Dim.face c true) y →
    A.act u (Dim.face c i) (A.glue u c x y) = (if i then y else x)
  glue (u v : Dim) (c d : Nat) (h : v c = .inr d) ⦃x y : X⦄ :
    A.ok (u ≫ᵈ Dim.face c false) x → A.ok (u ≫ᵈ Dim.face c true) y →
    A.act u v (A.glue u c x y) = A.glue (u ≫ᵈ v) d
      (A.act (u ≫ᵈ Dim.face c false) (Dim.cut v c d) x)
      (A.act (u ≫ᵈ Dim.face c true) (Dim.cut v c d) y)

structure Valid (A : Fam X) (a : Code) : Prop where
  laws : A.Laws
  tr : A.Tr a
end Fam
end FomegaCollapse
