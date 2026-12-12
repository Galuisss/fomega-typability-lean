import FomegaCollapse.SourceSub

/-! The interpretation of a constructor as the type of an iterator. -/
namespace FomegaCollapse.Positive

def κ : Nat → Kind
  | 0 => .star
  | r+1 => .arr (κ r) (κ r)

@[simp] theorem κ_order (r : Nat) : (κ r).order = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [κ, Kind.order, ih]

variable {V W : List Kind} {i j : Kind}

def J (V : List Kind) : Con V .star := .all .star (.arr (.var .top) (.var .top))

def C (V : List Kind) : Con V .star :=
  .all .star (.all .star (.all .star
    (.arr (.var (.old (.old .top))) (.arr (.var (.old .top)) (.arr (.var .top) (J _))))))

/-- At the next kind, a realizer acts on every lower-level input. -/
def L : (r : Nat) → {V : List Kind} → Con V (κ r) → Con V .star
  | 0, _, a => a
  | r+1, _, h => .all (κ r) (.arr
      (L r (.var .top)) (L r (.ap (h.ren KRen.wk) (.var .top))))

def sigma (r : Nat) (V : List Kind) : Con V .star :=
  .all (κ (r+1)) (.arr (L (r+1) (.var .top)) (.arr (C _) (J _)))

def square (r : Nat) (h : Con V (κ (r+1))) : Con V (κ (r+1)) :=
  .lam (.ap (h.ren KRen.wk) (.ap (h.ren KRen.wk) (.var .top)))

def initial : (r : Nat) → (V : List Kind) → Con V (κ (r+1))
  | 0, _ => .lam (.arr (J _) (.var .top))
  | r+1, _ => .lam (square r (.var .top))

@[simp] theorem J_ren (ρ : KRen V W) : (J V).ren ρ = J W := rfl
@[simp] theorem J_sub (s : KSub V W) : (J V).sub s = J W := rfl
@[simp] theorem C_ren (ρ : KRen V W) : (C V).ren ρ = C W := rfl
@[simp] theorem C_sub (s : KSub V W) : (C V).sub s = C W := rfl

@[simp] theorem L_ren (r : Nat) (a : Con V (κ r)) (ρ : KRen V W) :
    (L r a).ren ρ = L r (a.ren ρ) := by
  induction r generalizing V W with
  | zero => rfl
  | succ r ih =>
    simp only [L, Con.ren, ih]
    erw [Con.ren_ren a, Con.ren_ren a]
    rfl

@[simp] theorem L_sub (r : Nat) (a : Con V (κ r)) (s : KSub V W) :
    (L r a).sub s = L r (a.sub s) := by
  induction r generalizing V W with
  | zero => rfl
  | succ r ih =>
    simp only [L, Con.sub, ih]
    erw [Con.sub_wk a s]
    rfl

@[simp] theorem sigma_ren (r : Nat) (ρ : KRen V W) : (sigma r V).ren ρ = sigma r W := by
  simp only [sigma, Con.ren, L_ren, C_ren, J_ren]
  rfl

@[simp] theorem square_ren (r : Nat) (a : Con V (κ (r+1))) (ρ : KRen V W) :
    (square r a).ren ρ = square r (a.ren ρ) := by
  simp only [square, Con.ren]
  erw [Con.ren_ren a, Con.ren_ren a]
  rfl

@[simp] theorem square_sub (r : Nat) (a : Con V (κ (r+1))) (s : KSub V W) :
    (square r a).sub s = square r (a.sub s) := by
  simp only [square, Con.sub]
  erw [Con.sub_wk a s]
  rfl

@[simp] theorem initial_ren (r : Nat) (ρ : KRen V W) :
    (initial r V).ren ρ = initial r W := by cases r <;> rfl

def body (r : Nat) (h : Con V (κ (r+1))) : Con (κ r :: V) .star :=
  .arr (L r (.var .top)) (L r (.ap (h.ren KRen.wk) (.var .top)))

theorem L_succ (r : Nat) (h : Con V (κ (r+1))) :
    L (r+1) h = .all (κ r) (body r h) := rfl

@[simp] theorem body_open (r : Nat) (h : Con V (κ (r+1))) (a : Con V (κ r)) :
    (body r h).openAt a = .arr (L r a) (L r (.ap h a)) := by
  have e := Con.open_wk h a
  unfold Con.openAt at *
  simp only [body, Con.sub, L_sub]
  erw [e]
  rfl

@[simp] theorem sigma_open (r : Nat) (h : Con V (κ (r+1))) :
    Con.openAt (.arr (L (r+1) (.var .top)) (.arr (C _) (J _))) h =
      .arr (L (r+1) h) (.arr (C _) (J _)) := by
  simp only [Con.openAt, Con.sub, L_sub, C_sub, J_sub]
  rfl

theorem square_beta (r : Nat) (h : Con V (κ (r+1))) (a : Con V (κ r)) :
    Con.Conv (.ap (square r h) a) (.ap h (.ap h a)) := by
  refine Con.Conv.trans (.beta _ _) ?_
  have e := Con.open_wk h a
  unfold Con.openAt at *
  simp only [Con.sub]
  erw [e]
  exact .refl _

theorem initial_beta (r : Nat) (p : Con V (κ (r+1))) :
    Con.Conv (.ap (initial (r+1) V) p) (square r p) := by
  refine Con.Conv.trans (.beta _ _) ?_
  simp only [Con.openAt, square_sub, Con.sub]
  exact .refl _

theorem L_conv (r : Nat) {a b : Con V (κ r)} (h : a.Conv b) :
    (L r a).Conv (L r b) := by
  induction r generalizing V with
  | zero => exact h
  | succ r ih =>
    exact .all (.arr (.refl _) (ih (.ap (h.ren KRen.wk) (.refl _))))

end FomegaCollapse.Positive
