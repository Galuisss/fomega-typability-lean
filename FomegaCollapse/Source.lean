import FomegaCollapse.Terms

namespace FomegaCollapse

/-- Kinds of the source calculus, with no upper bound on order. -/
inductive Kind where
  | star
  | arr (dom cod : Kind)
  deriving DecidableEq, Repr

def Kind.order : Kind → Nat
  | .star => 0
  | .arr a b => max (a.order + 1) b.order


/-- Constructor variables. The first entry of the context is the nearest binder. -/
inductive KVar : List Kind → Kind → Type where
  | top {V k} : KVar (k :: V) k
  | old {V j k} (x : KVar V k) : KVar (j :: V) k
  deriving Repr

/-- Intrinsically kinded constructors. Lambda/application act on constructors;
    arrow and universal quantification construct types. -/
inductive Con : List Kind → Kind → Type where
  | var {V k} (x : KVar V k) : Con V k
  | ap {V j k} (f : Con V (.arr j k)) (x : Con V j) : Con V k
  | lam {V j k} (a : Con (j :: V) k) : Con V (.arr j k)
  | arr {V} (a b : Con V .star) : Con V .star
  | all {V} (j : Kind) (a : Con (j :: V) .star) : Con V .star
  deriving Repr

abbrev KRen (V W : List Kind) := ∀ ⦃k⦄, KVar V k → KVar W k
abbrev KSub (V W : List Kind) := ∀ ⦃k⦄, KVar V k → Con W k

section
variable {V W Z : List Kind} {j k : Kind}

def KRen.wk : KRen V (j :: V) := fun ⦃_⦄ x => .old x

def KRen.lift (r : KRen V W) (j : Kind) : KRen (j :: V) (j :: W)
  | _, .top => .top
  | _, .old x => .old (r x)

def Con.ren : {V W : List Kind} → {k : Kind} → KRen V W → Con V k → Con W k
  | _, _, _, r, .var x => .var (r x)
  | _, _, _, r, .ap a b => .ap (a.ren r) (b.ren r)
  | _, _, _, r, .lam a => .lam (a.ren (KRen.lift r _))
  | _, _, _, r, .arr a b => .arr (a.ren r) (b.ren r)
  | _, _, _, r, .all j a => .all j (a.ren (KRen.lift r j))

def KSub.lift (s : KSub V W) (j : Kind) : KSub (j :: V) (j :: W)
  | _, .top => .var .top
  | _, .old x => (s x).ren KRen.wk

def KSub.first (a : Con V j) : KSub (j :: V) V
  | _, .top => a
  | _, .old x => .var x

def Con.sub : {V W : List Kind} → {k : Kind} → KSub V W → Con V k → Con W k
  | _, _, _, s, .var x => s x
  | _, _, _, s, .ap a b => .ap (a.sub s) (b.sub s)
  | _, _, _, s, .lam a => .lam (a.sub (KSub.lift s _))
  | _, _, _, s, .arr a b => .arr (a.sub s) (b.sub s)
  | _, _, _, s, .all j a => .all j (a.sub (KSub.lift s j))

def Con.openAt (a : Con (j :: V) k) (b : Con V j) := a.sub (KSub.first b)

end

/-- The least congruence containing constructor β. No η rule is used. -/
inductive Con.Conv : {V : List Kind} → {k : Kind} → Con V k → Con V k → Prop where
  | refl {V k} (a : Con V k) : Con.Conv a a
  | symm {V k} {a b : Con V k} : Con.Conv a b → Con.Conv b a
  | trans {V k} {a b c : Con V k} : Con.Conv a b → Con.Conv b c → Con.Conv a c
  | ap {V i k} {f g : Con V (.arr i k)} {a b : Con V i} :
      Con.Conv f g → Con.Conv a b → Con.Conv (.ap f a) (.ap g b)
  | lam {V i k} {a b : Con (i :: V) k} :
      Con.Conv a b → Con.Conv (.lam a) (.lam b)
  | arr {V} {a b c d : Con V .star} :
      Con.Conv a b → Con.Conv c d → Con.Conv (.arr a c) (.arr b d)
  | all {V i} {a b : Con (i :: V) .star} :
      Con.Conv a b → Con.Conv (.all i a) (.all i b)
  | beta {V i k} (a : Con (i :: V) k) (b : Con V i) :
      Con.Conv (.ap (.lam a) b) (a.openAt b)

abbrev OCtx (V : List Kind) := List (Con V .star)

def OCtx.wk {V : List Kind} (Γ : OCtx V) (k : Kind) : OCtx (k :: V) :=
  Γ.map (Con.ren KRen.wk)

/-- Curry-style assignment of Fω types to undecorated terms.
    The weakening in gen enforces freshness in every assumption. -/
inductive Omega : {V : List Kind} → OCtx V → Tm → Con V .star → Prop where
  | var {V} {Γ : OCtx V} {i a} (h : Γ[i]? = some a) : Omega Γ (.var i) a
  | ap {V} {Γ : OCtx V} {f x a b} :
      Omega Γ f (.arr a b) → Omega Γ x a → Omega Γ (.ap f x) b
  | lam {V} {Γ : OCtx V} {t a b} :
      Omega (a :: Γ) t b → Omega Γ (.lam t) (.arr a b)
  | gen {V} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} :
      Omega (OCtx.wk Γ i) t a → Omega Γ t (.all i a)
  | inst {V} {Γ : OCtx V} {t i} {a : Con (i :: V) .star} (b : Con V i) :
      Omega Γ t (.all i a) → Omega Γ t (a.openAt b)
  | conv {V} {Γ : OCtx V} {t a b} :
      Omega Γ t a → Con.Conv a b → Omega Γ t b

end FomegaCollapse
