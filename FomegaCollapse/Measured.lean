import FomegaCollapse.RankRules

/-! Derivations measured by a function of each judgment type. -/
namespace FomegaCollapse

abbrev Weight := ∀ {V : List Kind}, Con V .star → Nat

inductive Measured (μ : Weight) (r h : Nat) :
    {V : List Kind} → OCtx V → Tm → Con V .star → Prop where
  | var {V} {Γ : OCtx V} {i a} (hx : Γ[i]? = some a) (ha : a.Fits r) (ht : μ a ≤ h) :
      Measured μ r h Γ (.var i) a
  | ap {V} {Γ : OCtx V} {f x a b} :
      Measured μ r h Γ f (.arr a b) → Measured μ r h Γ x a →
      μ b ≤ h → Measured μ r h Γ (.ap f x) b
  | lam {V} {Γ : OCtx V} {t a b} :
      Measured μ r h (a :: Γ) t b → a.Fits r → μ (.arr a b) ≤ h →
      Measured μ r h Γ (.lam t) (.arr a b)
  | gen {V} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} :
      Measured μ r h (OCtx.wk Γ i) t a → i.order ≤ r → μ (.all i a) ≤ h →
      Measured μ r h Γ t (.all i a)
  | inst {V} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} (b : Con V i) :
      Measured μ r h Γ t (.all i a) → b.Fits r → μ (a.openAt b) ≤ h →
      Measured μ r h Γ t (a.openAt b)
  | conv {V} {Γ : OCtx V} {t a b} :
      Measured μ r h Γ t a → Con.Conv a b → b.Fits r → μ b ≤ h → Measured μ r h Γ t b

variable {V : List Kind} {Γ : OCtx V} {A : Con V .star} {m : Tm}
variable {μ : Weight} {r h d : Nat}

theorem Measured.ranked (ht : Measured μ r h Γ m A) : Ranked r Γ m A := by
  induction ht with
  | var e ha _ => exact .var e ha
  | ap _ _ _ ih jh => exact .ap ih jh
  | lam _ ha _ ih => exact .lam ih ha
  | gen _ hj _ ih => exact .gen ih hj
  | inst b _ hb _ ih => exact .inst b ih hb
  | conv _ e ha _ ih => exact .conv ih e ha

theorem Measured.le (ht : Measured μ r h Γ m A) : μ A ≤ h := by cases ht <;> assumption

theorem Measured.mono (ht : Measured μ r h Γ m A) (hd : h ≤ d) : Measured μ r d Γ m A := by
  induction ht with
  | var e ha hu => exact .var e ha (Nat.le_trans hu hd)
  | ap _ _ hu ih jh => exact .ap ih jh (Nat.le_trans hu hd)
  | lam _ ha hu ih => exact .lam ih ha (Nat.le_trans hu hd)
  | gen _ hj hu ih => exact .gen ih hj (Nat.le_trans hu hd)
  | inst b _ hb hu ih => exact .inst b ih hb (Nat.le_trans hu hd)
  | conv _ e ha hu ih => exact .conv ih e ha (Nat.le_trans hu hd)

theorem Ranked.measured (ht : Ranked r Γ m A) (μ : Weight) :
    ∃ h, Measured μ r h Γ m A := by
  induction ht with
  | var e ha => exact ⟨_,.var e ha (Nat.le_refl _)⟩
  | @ap V Γ f x a b _ _ ih jh =>
    obtain ⟨i,hf⟩ := ih
    obtain ⟨j,hx⟩ := jh
    refine ⟨max (max i j) (μ b),.ap (hf.mono ?_) (hx.mono ?_) (Nat.le_max_right ..)⟩ <;> omega
  | lam _ ha ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.lam (ht.mono (Nat.le_max_left ..)) ha (Nat.le_max_right ..)⟩
  | gen _ hj ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.gen (ht.mono (Nat.le_max_left ..)) hj (Nat.le_max_right ..)⟩
  | inst b _ hb ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.inst b (ht.mono (Nat.le_max_left ..)) hb (Nat.le_max_right ..)⟩
  | conv _ e ha ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.conv (ht.mono (Nat.le_max_left ..)) e ha (Nat.le_max_right ..)⟩

end FomegaCollapse
