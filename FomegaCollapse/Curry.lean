import FomegaCollapse.Types
import FomegaCollapse.Terms

namespace FomegaCollapse

abbrev Ctx (V : World) := List (Ty V)

variable {V : World}
def Ctx.wk (Γ : Ctx V) (k : Nat) : Ctx (Next V k) :=
  Γ.map (Ty.ren Ren.wk)

/-- Curry assignment in F₁, with a fresh constructor introduced by gen. -/
inductive Has : {V : World} → Ctx V → Tm → Ty V → Prop where
  | var {V : World} {Γ : Ctx V} {i A} (h : Γ[i]? = some A) : Has Γ (.var i) A
  | ap {V : World} {Γ : Ctx V} {f x A B} :
      Has Γ f (.arr A B) → Has Γ x A → Has Γ (.ap f x) B
  | lam {V : World} {Γ : Ctx V} {t A B} :
      Has (A::Γ) t B → Has Γ (.lam t) (.arr A B)
  | gen {V : World} {Γ : Ctx V} {t} {k : Nat} {A : Ty (Next V k)} :
      Has (Ctx.wk Γ k) t A → Has Γ t (.all k A)
  | inst {V : World} {Γ : Ctx V} {t} {k : Nat} {A : Ty (Next V k)} (C : Tpl V k) :
      Has Γ t (.all k A) → Has Γ t (A.sub (Sub.openAt C))

end FomegaCollapse
