import FomegaCollapse.PositiveNormal
import FomegaCollapse.Spine

/-! Compatible multi-step beta reduction on undecorated terms. -/
namespace FomegaCollapse

inductive Steps : Tm → Tm → Prop where
  | refl (t : Tm) : Steps t t
  | trans {t u v : Tm} : Steps t u → Steps u v → Steps t v
  | ap {f g x y : Tm} : Steps f g → Steps x y → Steps (.ap f x) (.ap g y)
  | lam {t u : Tm} : Steps t u → Steps (.lam t) (.lam u)
  | beta (x t : Tm) : Steps (.ap (.lam t) x) (t.sub (Tm.first x))

namespace Tm

theorem rep_add (f x : Tm) (m n : Nat) :
    rep f (rep f x m) n = rep f x (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, ih]; rfl

theorem chain_ren (r n : Nat) (ρ : Nat → Nat) : (chain r n).ren ρ = chain r n := by
  induction n generalizing ρ with
  | zero => cases r <;> rfl
  | succ n ih => simp only [chain, square, ren, up, ih]

theorem rep_K_ren (n : Nat) (x : Tm) (ρ : Nat → Nat) :
    (rep K x n).ren ρ = rep K (x.ren ρ) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, ren, ih]; rfl

theorem rep_D_K_ren (n : Nat) (ρ : Nat → Nat) :
    (rep D K n).ren ρ = rep D K n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, ren, ih]; rfl

end Tm

namespace Steps
open Tm Spine
variable {x y f g : Tm}

theorem square_ap (f x : Tm) : Steps (.ap (square f) x) (.ap f (.ap f x)) := by
  refine Steps.trans (.beta x _) ?_
  simp only [sub, first, sub_wk]
  exact .refl _

theorem D_ap (f : Tm) : Steps (.ap D f) (square f) := .beta _ _

theorem ap_twice {m : Nat} (h : ∀ t, Steps (.ap g t) (rep f t m)) (x : Tm) :
    Steps (.ap g (.ap g x)) (rep f x (m * 2)) := by
  rw [Nat.mul_two, ← rep_add]
  exact (Steps.ap (.refl _) (h x)).trans (h _)

theorem rep_D (f : Tm) (n : Nat) (x : Tm) :
    Steps (.ap (rep D f n) x) (rep f x (2 ^ n)) := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih =>
    rw [rep, Nat.pow_succ]
    exact ((D_ap _).ap (.refl _)).trans ((square_ap _ _).trans (ap_twice ih x))

theorem chain_ap (r n : Nat) (x : Tm) :
    Steps (.ap (chain r n) x) (rep (seed r) x (2 ^ n)) := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih =>
    rw [chain, Nat.pow_succ]
    exact (square_ap _ _).trans (ap_twice ih x)

theorem rep_K (m i : Nat) :
    Steps (rep K (.var i) m) (Nat.repeat Tm.lam m (.var (i + m))) := by
  induction m generalizing i with
  | zero => exact .refl _
  | succ m ih =>
    have h : Steps (rep K (.var i) (m+1)) (.lam (rep K ((Tm.var i).ren Nat.succ) m)) := by
      rw [← rep_K_ren]
      exact .beta _ _
    rw [show i + (m+1) = (i+1) + m by omega]
    exact h.trans (.lam (ih (i+1)))

private theorem square_K {m : Nat} (hr : f.ren Nat.succ = f)
    (h : ∀ x, Steps (.ap f x) (rep K x m)) :
    Steps (square f) (Nat.repeat Tm.lam (m * 2 + 1) (.var (m * 2))) := by
  have hb := rep_K (m * 2) 0
  rw [Nat.zero_add] at hb
  rw [square, hr]
  exact .lam ((ap_twice h _).trans hb)

theorem rep_D_K (n : Nat) :
    Steps (rep D K n) (Nat.repeat Tm.lam (2 ^ n + 1) (.var (2 ^ n))) := by
  cases n with
  | zero => exact .refl _
  | succ n =>
    rw [Nat.pow_succ]
    exact (D_ap _).trans (square_K (rep_D_K_ren n _) (rep_D K n))

theorem tail (r : Nat) (h : Steps x y) : Steps (Tm.tail r x) (Tm.tail r y) := by
  induction r generalizing x y with
  | zero => exact h
  | succ r ih => exact ih (.ap h (.refl _))

private theorem tower_shift (r n : Nat) : tower r (2 ^ n) = tower (r+1) n := by
  induction r with
  | zero => rfl
  | succ r ih => rw [tower_succ, ih, tower_succ (r+1)]

/-- Each additional argument D exponentiates the iteration count. -/
theorem rep_tail (r n : Nat) :
    Steps (Tm.tail r (rep D (seed r) n))
      (Nat.repeat Tm.lam (tower (r+1) n + 1) (.var (tower (r+1) n))) := by
  induction r generalizing n with
  | zero => exact rep_D_K n
  | succ r ih =>
    rw [← tower_shift (r+1)]
    exact (tail r (rep_D D n (seed r))).trans (ih _)

/-- For N = tower (r+1) n the chain reduces to λx y₁ … y_N. x. -/
theorem chain_normal (r n : Nat) :
    Steps (Tm.tail r (chain r n))
      (Nat.repeat Tm.lam (tower (r+1) n + 1) (.var (tower (r+1) n))) := by
  cases r with
  | zero =>
    cases n with
    | zero => exact .refl _
    | succ n =>
      rw [tower_succ, tower_zero, Nat.pow_succ]
      exact square_K (chain_ren 0 n _) (chain_ap 0 n)
  | succ r =>
    rw [← tower_shift (r+1)]
    exact (tail r (chain_ap (r+1) n (seed r))).trans (rep_tail _ _)

theorem chain_tail (r n : Nat) :
    ∃ b, Steps (Tm.tail r (chain r n))
      (Nat.repeat Tm.lam (tower (r+1) n + 1) b) :=
  ⟨_,chain_normal r n⟩

end Steps
end FomegaCollapse
