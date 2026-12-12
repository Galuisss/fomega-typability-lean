import FomegaCollapse.SourceEnv
import FomegaCollapse.Pi

namespace FomegaCollapse

/-- Interpret every kind using the same base family and tracked function spaces. -/
noncomputable def Fam.kinds {T : Type} [Inhabited T] (A : Fam T) :
    (k : Kind) → Fam (Val T k)
  | .star => A
  | .arr i k => (A.kinds i).pi (fun _ _ => A.kinds k)

theorem Fam.kinds_stable {T : Type} [Inhabited T] {A : Fam T}
    (hs : ∀ u, A.pull u = A) (k : Kind) (u : Dim) :
    (A.kinds k).pull u = A.kinds k := by
  induction k with
  | star => exact hs u
  | arr j k ih _ =>
    change ((A.kinds j).pi (fun _ _ => A.kinds k)).pull u =
      (A.kinds j).pi (fun _ _ => A.kinds k)
    rw [Fam.pull_pi, ih]

def Fam.kindCode (a : Code) : Kind → Code
  | .star => a
  | .arr i k => piCode •ₐ kindCode a i •ₐ (Code.K •ₐ (Code.K •ₐ kindCode a k))

theorem Fam.kinds_valid {T : Type} [Inhabited T] {A : Fam T} {a : Code}
    (ha : A.Valid a) (hs : ∀ u, A.pull u = A) (k : Kind) :
    (A.kinds k).Valid (kindCode a k) := by
  induction k with
  | star => exact ha
  | arr j k ih jh =>
    apply Fam.Valid.pi ih
    constructor
    · intro u x p _
      simpa only [Code.K_app] using jh
    · intro u v x _
      exact (Fam.kinds_stable hs k v).symm

/-- A tracked interpretation of kinds, arrow and universal quantification. -/
structure Frame (T : Type) [Inhabited T] where
  space (k : Kind) : Fam (Val T k)
  code (k : Kind) : Code
  valid (k : Kind) : (space k).Valid (code k)
  stable (k : Kind) (u : Dim) : (space k).pull u = space k
  pi (j k : Kind) : space (.arr j k) = (space j).pi (fun _ _ => space k)
  arr : T → T → T
  arrCode : Code
  arr_real ⦃x y : T⦄ ⦃p q : Code⦄ :
    (space .star).real Dim.id x p → (space .star).real Dim.id y q →
    (space .star).real Dim.id (arr x y) (arrCode •ₐ p •ₐ q)
  arr_nat (u : Dim) ⦃x y : T⦄ :
    (space .star).ok Dim.id x → (space .star).ok Dim.id y →
    (space .star).act Dim.id u (arr x y) =
      arr ((space .star).act Dim.id u x) ((space .star).act Dim.id u y)
  all (j : Kind) : (Dim → Val T j → T) → T
  allCode (j : Kind) : Code
  all_real (j : Kind) ⦃f : Dim → Val T j → T⦄ ⦃p : Code⦄ :
    (space (.arr j .star)).real Dim.id f p →
    (space .star).real Dim.id (all j f) (allCode j •ₐ p)
  all_nat (j : Kind) (u : Dim) ⦃f : Dim → Val T j → T⦄ :
    (space (.arr j .star)).ok Dim.id f →
    (space .star).act Dim.id u (all j f) = all j ((space (.arr j .star)).act Dim.id u f)

end FomegaCollapse
