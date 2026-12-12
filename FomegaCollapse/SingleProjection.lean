import FomegaCollapse.Target
import FomegaCollapse.Jump

/-! Allowing constructor variables but only one of the two projections
leaves exactly the simply typable terms. -/
namespace FomegaCollapse

inductive SimpleTy where
  | base
  | arr (a b : SimpleTy)

inductive Simple : List SimpleTy → Tm → SimpleTy → Prop where
  | var {Γ : List SimpleTy} {i A} : Γ[i]? = some A → Simple Γ (.var i) A
  | ap {Γ f x A B} : Simple Γ f (.arr A B) → Simple Γ x A → Simple Γ (.ap f x) B
  | lam {Γ t A B} : Simple (A::Γ) t B → Simple Γ (.lam t) (.arr A B)

namespace Target

/-- Each instantiation uses a variable or the fixed projection b. -/
inductive SingleProjection (b : Bool) : {V : World} → Ctx V → Tm → Ty V → Prop where
  | var {V : World} {Γ : Ctx V} {i A} (h : Γ[i]? = some A) :
      SingleProjection b Γ (.var i) A
  | ap {V : World} {Γ : Ctx V} {f x A B} :
      SingleProjection b Γ f (.arr A B) → SingleProjection b Γ x A →
      SingleProjection b Γ (.ap f x) B
  | lam {V : World} {Γ : Ctx V} {t A B} :
      Binary A → SingleProjection b (A::Γ) t B → SingleProjection b Γ (.lam t) (.arr A B)
  | gen {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} :
      SingleProjection b (Ctx.wk Γ 2) t A → SingleProjection b Γ t (.all 2 A)
  | instVar {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} (x : V 2) :
      SingleProjection b Γ t (.all 2 A) →
      SingleProjection b Γ t (A.sub (Sub.openAt (Tpl.atom x)))
  | instProj {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} :
      SingleProjection b Γ t (.all 2 A) →
      SingleProjection b Γ t (A.sub (Sub.openAt (Pick.tpl (.inl b))))

namespace SingleProjection
variable {V W : World} {n : Nat} {Γ : Ctx V} {A : Ty V} {t : Tm} {b : Bool}

theorem mini (h : SingleProjection b Γ t A) : Mini Γ t A := by
  induction h with
  | var e => exact .var e
  | ap _ _ ih jh => exact .ap ih jh
  | lam ha _ ih => exact .lam ha ih
  | gen _ ih => exact .gen ih
  | instVar x _ ih => exact .inst (.inr x) ih
  | instProj _ ih => exact .inst (.inl b) ih

private def branch (b : Bool) : {n : Nat} → (Fin n → SimpleTy) → SimpleTy
  | 0, _ => .base
  | k+1, a => a (if b then Fin.last k else 0)

def erase (b : Bool) : {V : World} → Ty V → SimpleTy
  | _, .app _ a => branch b (fun i => erase b (a i))
  | _, .arr A B => .arr (erase b A) (erase b B)
  | _, .all _ A => erase b A

theorem erase_ren (b : Bool) (r : Ren V W) (A : Ty V) : erase b (A.ren r) = erase b A := by
  induction A generalizing W with
  | app _ _ ih => simp only [Ty.ren, erase, ih]
  | arr _ _ ih jh => simp only [Ty.ren, erase, ih, jh]
  | all _ _ ih => exact ih _

private inductive Choice (b : Bool) (W : World) : {n : Nat} → Tpl W n → Prop where
  | var {n : Nat} (x : W n) : Choice b W (Tpl.atom x)
  | proj : Choice b W (Pick.tpl (.inl b))

private theorem Choice.run {c : Tpl W n} (hc : Choice b W c) (a : Fin n → Ty W) :
    erase b (Tpl.run c a) = branch b (fun i => erase b (a i)) := by
  cases hc with
  | var => rfl
  | proj => cases b <;> rfl

private theorem Choice.ren {c : Tpl V n} (hc : Choice b V c) (r : Ren V W) :
    Choice b W (c.ren (Ren.slots r n)) := by
  cases hc with
  | var x => rw [Tpl.atom_ren]; exact .var _
  | proj => rw [Pick.tpl_ren]; exact .proj

private theorem erase_sub (A : Ty V) (s : Sub V W)
    (hs : ∀ ⦃k⦄ (x : V k), Choice b W (s x)) : erase b (A.sub s) = erase b A := by
  induction A generalizing W with
  | app x _ ih => simp only [Ty.sub, (hs x).run, erase, fun i => ih i s hs]
  | arr _ _ ih jh => simp only [Ty.sub, erase, ih s hs, jh s hs]
  | all k _ ih =>
    apply ih (Sub.lift s k)
    intro j x
    cases x with
    | top => exact .var _
    | old y => exact (hs y).ren _

private theorem erase_open (A : Ty (Next V 2)) {c : Tpl V 2} (hc : Choice b V c) :
    erase b (A.sub (Sub.openAt c)) = erase b (.all 2 A) := by
  apply erase_sub A
  intro k x
  cases x with
  | top => exact hc
  | old => exact .var _

theorem simple (h : SingleProjection b Γ t A) :
    Simple (Γ.map (erase b)) t (erase b A) := by
  induction h with
  | var e => exact .var (by simp [List.getElem?_map,e])
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ _ ih => exact .lam ih
  | gen _ ih =>
    simpa only [Ctx.wk, List.map_map, Function.comp_def, erase_ren, erase] using ih
  | instVar x _ ih => rwa [erase_open _ (.var x)]
  | instProj _ ih => rwa [erase_open _ .proj]

end SingleProjection
end Target

namespace SimpleTy
def binary : SimpleTy → Ty Target.OnlyBase
  | .base => .app .b Fin.elim0
  | .arr A B => .arr A.binary B.binary

theorem binary_ok (A : SimpleTy) : Target.Binary A.binary := by
  induction A with
  | base => exact ⟨.inl rfl,fun i => Fin.elim0 i⟩
  | arr _ _ ha hb => exact ⟨ha,hb⟩

def zero : SimpleTy → Con [.star] .star
  | .base => .var .top
  | .arr A B => .arr A.zero B.zero

theorem zero_fits (A : SimpleTy) : A.zero.Fits 0 := by
  induction A with
  | base => exact Nat.le_refl 0
  | arr _ _ ha hb => exact ⟨ha,hb⟩
end SimpleTy

variable {t : Tm} {Δ : List SimpleTy} {B : SimpleTy}

theorem Simple.single (h : Simple Δ t B) (b : Bool) :
    Target.SingleProjection b (Δ.map SimpleTy.binary) t B.binary := by
  induction h with
  | var e => exact .var (by simp [List.getElem?_map,e])
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ih => exact .lam (SimpleTy.binary_ok _) ih

theorem Simple.zero (h : Simple Δ t B) :
    Ranked 0 (Δ.map SimpleTy.zero) t B.zero := by
  induction h with
  | var e => exact .var (by simp [List.getElem?_map,e]) (SimpleTy.zero_fits _)
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ih => exact .lam ih (SimpleTy.zero_fits _)

theorem one_projection_iff (b : Bool) (t : Tm) (n : Nat) :
    (∃ (Γ : Ctx Target.OnlyBase) (A : Ty Target.OnlyBase),
      Γ.length = n ∧ Target.BinaryCtx Γ ∧ Target.SingleProjection b Γ t A) ↔
    (∃ (Δ : List SimpleTy) (B : SimpleTy), Δ.length = n ∧ Simple Δ t B) := by
  constructor
  · rintro ⟨Γ,A,rfl,_,h⟩
    exact ⟨_,_,List.length_map _,h.simple⟩
  · rintro ⟨Δ,B,rfl,h⟩
    refine ⟨_,_,List.length_map _,?_,h.single b⟩
    intro X hx
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx
    exact Y.binary_ok

theorem Target.SingleProjection.no_DDK {b : Bool} {V : World} {Γ : Ctx V} {A : Ty V} :
    ¬ SingleProjection b Γ (.ap (.ap Tm.D Tm.D) Tm.K) A :=
  fun h => Ranked.no_DDK h.simple.zero

end FomegaCollapse
