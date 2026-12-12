import FomegaCollapse.SourceSub

namespace FomegaCollapse

/-- All kinds occurring in this constructor have order at most r. -/
def Con.Fits (r : Nat) : {V : List Kind} → {k : Kind} → Con V k → Prop
  | _, k, .var _ => k.order ≤ r
  | _, _, .ap f x => f.Fits r ∧ x.Fits r
  | _, .arr j k, .lam a => (Kind.arr j k).order ≤ r ∧ a.Fits r
  | _, _, .arr a b => a.Fits r ∧ b.Fits r
  | _, _, .all j a => j.order ≤ r ∧ a.Fits r

variable {V W Z : List Kind}

def KSub.Fits (r : Nat) (s : KSub V W) : Prop :=
  ∀ ⦃k⦄ (x : KVar V k), k.order ≤ r → (s x).Fits r

/-- The order-r fragment. Its rules record the kind bound also for
vacuous quantifiers, abstraction domains, and instantiating constructors. -/
inductive Ranked (r : Nat) : {V : List Kind} → OCtx V → Tm → Con V .star → Prop where
  | var {V : List Kind} {Γ : OCtx V} {i a} (h : Γ[i]? = some a) (ha : a.Fits r) : Ranked r Γ (.var i) a
  | ap {V : List Kind} {Γ : OCtx V} {f x a b} :
      Ranked r Γ f (.arr a b) → Ranked r Γ x a → Ranked r Γ (.ap f x) b
  | lam {V : List Kind} {Γ : OCtx V} {t a b} :
      Ranked r (a :: Γ) t b → a.Fits r → Ranked r Γ (.lam t) (.arr a b)
  | gen {V : List Kind} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} :
      Ranked r (OCtx.wk Γ i) t a → i.order ≤ r → Ranked r Γ t (.all i a)
  | inst {V : List Kind} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} (b : Con V i) :
      Ranked r Γ t (.all i a) → b.Fits r → Ranked r Γ t (a.openAt b)
  | conv {V : List Kind} {Γ : OCtx V} {t a b} :
      Ranked r Γ t a → Con.Conv a b → b.Fits r → Ranked r Γ t b

def EndAt (r : Nat) (m : Tm) : Prop :=
  ∃ (V : List Kind) (a : Con V .star), Ranked r [] m (.arr a a)

end FomegaCollapse
