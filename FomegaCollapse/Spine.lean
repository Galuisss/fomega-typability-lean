import FomegaCollapse.Source

/-! The length of the arrow spine is computed without choosing constructor
normal forms. An uninstantiated constructor returns zero at all inputs. -/

namespace FomegaCollapse.Spine

def Dom : Kind → Type
  | .star => Nat
  | .arr i j => Dom i → Dom j

def zero : (k : Kind) → Dom k
  | .star => (0 : Nat)
  | .arr _ j => fun _ => zero j

abbrev Assignment (V : List Kind) := ∀ ⦃k⦄, KVar V k → Dom k
variable {V W : List Kind} {i k : Kind}

def zeros (V : List Kind) : Assignment V := fun ⦃k⦄ _ => zero k

def bind (ρ : Assignment V) (x : Dom i) : Assignment (i :: V)
  | _, .top => x
  | _, .old y => ρ y

def eval : {V : List Kind} → {k : Kind} → Con V k → Assignment V → Dom k
  | _, _, .var x, ρ => ρ x
  | _, _, .ap f x, ρ => eval f ρ (eval x ρ)
  | _, _, .lam a, ρ => fun x => eval a (bind ρ x)
  | _, _, .arr _ b, ρ => Nat.succ (eval b ρ)
  | _, _, .all j a, ρ => eval a (bind ρ (zero j))

@[simp] theorem bind_zeros (V : List Kind) (i : Kind) :
    bind (zeros V) (zero i) = zeros (i :: V) := by
  funext k x
  cases x <;> rfl

theorem eval_ren (a : Con V k) (r : KRen V W) (ρ : Assignment V) (τ : Assignment W)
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
  | arr _ _ _ jh => rw [Con.ren,eval,eval,jh r ρ τ h]
  | all _ _ ih =>
    rw [Con.ren,eval,eval]
    apply ih
    intro j x
    cases x with
    | top => rfl
    | old y => exact h y

theorem eval_sub (a : Con V k) (s : KSub V W) (ρ : Assignment V) (τ : Assignment W)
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
  | arr _ _ _ jh => rw [Con.sub,eval,eval,jh s ρ τ h]
  | all l _ ih =>
    rw [Con.sub,eval,eval]
    apply ih
    intro j x
    cases x with
    | top => rfl
    | old y =>
      exact (eval_ren (s y) KRen.wk τ (bind τ (zero l)) (by intros; rfl)).trans (h y)

theorem eval_open (a : Con (i :: V) k) (b : Con V i) (ρ : Assignment V) :
    eval (a.openAt b) ρ = eval a (bind ρ (eval b ρ)) := by
  apply eval_sub
  intro j x
  cases x <;> rfl

theorem eval_conv {A B : Con V k} (h : A.Conv B) (ρ : Assignment V) :
    eval A ρ = eval B ρ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jh => exact (ih ρ).trans (jh ρ)
  | ap _ _ ih jh => rw [eval,eval,ih ρ,jh ρ]
  | lam _ ih => rw [eval,eval]; funext; apply ih
  | arr _ _ _ jh => rw [eval,eval,jh ρ]
  | all _ ih => rw [eval,eval]; apply ih
  | beta a b => exact (eval_open a b ρ).symm

def value (A : Con V .star) : Nat := eval A (zeros V)

theorem value_conv {A B : Con V .star} (h : A.Conv B) : value A = value B :=
  eval_conv h _

@[simp] theorem value_arr (A B : Con V .star) : value (.arr A B) = value B + 1 := rfl

@[simp] theorem value_all (i : Kind) (A : Con (i :: V) .star) :
    value (.all i A) = value A := by rw [value,eval,bind_zeros]; rfl

@[simp] theorem value_ren (A : Con V .star) (r : KRen V W) :
    value (A.ren r) = value A := eval_ren A r _ _ (by intros; rfl)

def tower : Nat → Nat → Nat
  | 0, h => h
  | r+1, h => 2 ^ tower r h

@[simp] theorem tower_zero (h : Nat) : tower 0 h = h := rfl
theorem tower_succ (r h : Nat) : tower (r+1) h = 2 ^ tower r h := rfl

def iterate (s : KSub V V) : Nat → Con V k → Con V k
  | 0, a => a
  | n+1, a => (iterate s n a).sub s

@[simp] theorem iterate_zero (s : KSub V V) (a : Con V k) : iterate s 0 a = a := rfl
theorem iterate_succ (s : KSub V V) (n : Nat) (a : Con V k) :
    iterate s (n+1) a = (iterate s n a).sub s := rfl

end FomegaCollapse.Spine
