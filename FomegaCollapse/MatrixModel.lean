import FomegaCollapse.Spine

/-! A two-observation model for the matrix of constructor equations.
At the base kind, arrows have value zero and quantifiers have value one. -/

namespace FomegaCollapse.Matrix

open Spine (Dom Assignment bind zero zeros)

variable {V W : List Kind} {i k : Kind}

def eval : {V : List Kind} → {k : Kind} → Con V k → Assignment V → Dom k
  | _, _, .var x, ρ => ρ x
  | _, _, .ap f x, ρ => eval f ρ (eval x ρ)
  | _, _, .lam a, ρ => fun x => eval a (bind ρ x)
  | _, _, .arr _ _, _ => (0 : Nat)
  | _, _, .all _ _, _ => (1 : Nat)

private theorem eval_ren (a : Con V k) (r : KRen V W) (ρ : Assignment V) (τ : Assignment W)
    (h : ∀ ⦃j⦄ (x : KVar V j), τ (r x) = ρ x) : eval (a.ren r) τ = eval a ρ := by
  induction a generalizing W with
  | var x => exact h x
  | ap _ _ ih jh => rw [Con.ren,eval,eval,ih r ρ τ h,jh r ρ τ h]
  | lam _ ih =>
    rw [Con.ren,eval,eval]
    funext z
    apply ih
    intro j x
    cases x with
    | top => rfl
    | old y => exact h y
  | arr | all => rfl

private theorem eval_sub (a : Con V k) (s : KSub V W) (ρ : Assignment V) (τ : Assignment W)
    (h : ∀ ⦃j⦄ (x : KVar V j), eval (s x) τ = ρ x) : eval (a.sub s) τ = eval a ρ := by
  induction a generalizing W with
  | var x => exact h x
  | ap _ _ ih jh => rw [Con.sub,eval,eval,ih s ρ τ h,jh s ρ τ h]
  | lam _ ih =>
    rw [Con.sub,eval,eval]
    funext z
    apply ih
    intro j x
    cases x with
    | top => rfl
    | old y =>
      exact (eval_ren (s y) KRen.wk τ (bind τ z) (by intros; rfl)).trans (h y)
  | arr | all => rfl

theorem eval_conv {A B : Con V k} (h : A.Conv B) (ρ : Assignment V) :
    eval A ρ = eval B ρ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jh => exact (ih ρ).trans (jh ρ)
  | ap _ _ ih jh => rw [eval,eval,ih ρ,jh ρ]
  | lam _ ih => rw [eval,eval]; funext; apply ih
  | arr | all => rfl
  | beta a b =>
    symm
    apply eval_sub a (KSub.first b) (bind ρ (eval b ρ))
    intro k x
    cases x <;> rfl

/-- Two logical relations. For four arguments at least one of the two
pairs must respect the base order. -/
def mono : (k : Kind) → Dom k → Dom k → Prop
  | .star, a, b => Nat.le a b
  | .arr i j, f, g => ∀ ⦃a b⦄, mono i a b → mono j (f a) (g b)

def quad : (k : Kind) → Dom k → Dom k → Dom k → Dom k → Prop
  | .star, a, b, c, d => Nat.le a b ∨ Nat.le c d
  | .arr i j, f, g, h, l =>
    ∀ ⦃a b c d⦄, quad i a b c d → quad j (f a) (g b) (h c) (l d)

private theorem zero_mono (k : Kind) : mono k (zero k) (zero k) := by
  induction k with
  | star => exact Nat.le_refl _
  | arr _ _ _ ih => exact fun _ _ _ => ih

private theorem zero_quad (k : Kind) : quad k (zero k) (zero k) (zero k) (zero k) := by
  induction k with
  | star => exact Or.inl (Nat.le_refl _)
  | arr _ _ _ ih => exact fun _ _ _ _ _ => ih

private theorem eval_mono (t : Con V k) (ρ τ : Assignment V)
    (h : ∀ ⦃j⦄ (x : KVar V j), mono j (ρ x) (τ x)) :
    mono k (eval t ρ) (eval t τ) := by
  induction t with
  | var x => exact h x
  | ap _ _ ih jh => exact ih ρ τ h (jh ρ τ h)
  | lam t ih =>
    intro a b e
    apply ih (bind ρ a) (bind τ b)
    intro j x
    cases x with
    | top => exact e
    | old y => exact h y
  | arr | all => exact Nat.le_refl _

private theorem eval_quad (t : Con V k) (ρ τ μ ν : Assignment V)
    (h : ∀ ⦃j⦄ (x : KVar V j), quad j (ρ x) (τ x) (μ x) (ν x)) :
    quad k (eval t ρ) (eval t τ) (eval t μ) (eval t ν) := by
  induction t with
  | var x => exact h x
  | ap _ _ ih jh => exact ih ρ τ μ ν h (jh ρ τ μ ν h)
  | lam t ih =>
    intro a b c d e
    apply ih (bind ρ a) (bind τ b) (bind μ c) (bind ν d)
    intro j x
    cases x with
    | top => exact e
    | old y => exact h y
  | arr | all => exact Or.inl (Nat.le_refl _)

def run (t : Con V k) := eval t (zeros V)

theorem run_mono (t : Con V k) : mono k (run t) (run t) :=
  eval_mono t _ _ (fun j _ => zero_mono j)

theorem run_quad (t : Con V k) : quad k (run t) (run t) (run t) (run t) :=
  eval_quad t _ _ _ _ (fun j _ => zero_quad j)

/-- Stability permits the argument to use no choice of counterexamples. -/
private theorem stable (k : Kind) (x y : Dom k) (h : ¬¬mono k x y) : mono k x y := by
  induction k with
  | star =>
    change Nat at x y
    exact Decidable.byContradiction (p := x ≤ y) h
  | arr i k _ ih =>
    intro a b e
    exact ih _ _ (fun bad => h (fun m => bad (m e)))

/-- This is where the order bound is used. For first-order functions,
the two pairs cannot both fail to be related. -/
theorem no_cross (ho : k.order ≤ 1) {a b c d : Dom k} (q : quad k a b c d)
    (h : ¬mono k a b) (g : ¬mono k c d) : False := by
  induction k with
  | star => exact q.elim h g
  | arr i k _ ih =>
    have low := Nat.max_le.mp ho
    have e : i = .star := by
      cases i with
      | star => rfl
      | arr j l => simp only [Kind.order] at low; omega
    subst i
    apply h
    intro x y hx
    apply stable
    intro hxy
    apply g
    intro u v _
    apply stable
    intro huv
    exact ih low.2 (q (a:=x) (b:=y) (c:=u) (d:=v) (Or.inl hx)) hxy huv

end FomegaCollapse.Matrix
