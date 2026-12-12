import FomegaCollapse.Model
import FomegaCollapse.Extract
import FomegaCollapse.App
import FomegaCollapse.Abs
import FomegaCollapse.Inst
import FomegaCollapse.Gen
import FomegaCollapse.TargetBridge
import FomegaCollapse.FiniteOrders
import FomegaCollapse.Cost
import FomegaCollapse.RankPrefix
import FomegaCollapse.NormalTerms
import FomegaCollapse.Matrix
import FomegaCollapse.TwoRigid
import FomegaCollapse.SingleProjection

/-!
# Collapse and Separation in the System Fω Typability Hierarchy

The input derivation may quantify over constructors of any finite kind.
The output derivation has the very same untyped term, and uses only binary
constructor variables, a single ground variable, and binary projections.
The same syntax supports the strict hierarchy of endomorphism typings,
and the comparison of minimum heights at orders one and two.
-/

namespace FomegaCollapse

variable {V : List Kind} {Γ : OCtx V} {m : Tm} {A : Con V .star}

theorem Omega.interpret (h : Omega Γ m A) : Interp model Γ m A := by
  induction h with
  | var hx => exact Interp.var hx
  | ap _ _ hf hx => exact hf.ap hx
  | lam _ hb => exact hb.lam
  | gen _ hb => exact hb.gen
  | inst b _ hf => exact hf.inst b
  | conv _ e ih => exact ih.conv e

/-- Only binary variables are quantified; instantiations are variables
or projections. The output context has as many term slots as the input. -/
theorem binary_collapse (h : Omega Γ m A) :
    ∃ (Δ : Ctx Target.OnlyBase) (B : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Target.BinaryCtx Δ ∧ Target.Binary B ∧ Target.Mini Δ m B :=
  h.interpret.extract

/-- Urzyczyn's Conjecture 2.3, with a fixed target constructor context. -/
theorem collapse (h : Omega Γ m A) :
    ∃ (Δ : Ctx Target.OnlyBase) (B : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Has Δ m B := by
  obtain ⟨Δ,B,e,_,_,t⟩ := binary_collapse h
  exact ⟨Δ,B,e,t.has⟩

theorem closed_collapse (h : Omega [] m A) :
    ∃ B : Ty Target.OnlyBase, Has [] m B := by
  obtain ⟨Δ,B,e,t⟩ := collapse h
  have hΔ : Δ = [] := List.length_eq_zero_iff.mp e
  exact ⟨B,hΔ ▸ t⟩

def OmegaTypable (m : Tm) : Prop :=
  ∃ (W : List Kind) (Ξ : OCtx W) (C : Con W .star), Omega Ξ m C

def BinaryTypable (m : Tm) : Prop :=
  ∃ (Δ : Ctx Target.OnlyBase) (B : Ty Target.OnlyBase),
    Target.BinaryCtx Δ ∧ Target.Binary B ∧ Target.Mini Δ m B

/-- Equivalence with the fragment used by the translation, in both directions. -/
theorem typability_iff (m : Tm) : OmegaTypable m ↔ BinaryTypable m := by
  constructor
  · rintro ⟨_,_,_,h⟩
    obtain ⟨Δ,B,_,g,b,t⟩ := binary_collapse h
    exact ⟨Δ,B,g,b,t⟩
  · rintro ⟨_,_,_,_,h⟩
    exact ⟨_,_,_,h.toOmega Target.singletonNames⟩

/-- The equivalence holds separately at each term-context length. -/
theorem typability_iff_at (m : Tm) (n : Nat) :
    (∃ (W : List Kind) (Ξ : OCtx W) (C : Con W .star), Ξ.length = n ∧ Omega Ξ m C) ↔
    (∃ (Δ : Ctx Target.OnlyBase) (B : Ty Target.OnlyBase), Δ.length = n ∧
      Target.BinaryCtx Δ ∧ Target.Binary B ∧ Target.Mini Δ m B) := by
  constructor
  · rintro ⟨_,_,_,rfl,h⟩
    exact binary_collapse h
  · rintro ⟨Δ,B,rfl,_,_,h⟩
    exact ⟨_,_,_,List.length_map _,h.toOmega Target.singletonNames⟩

/-- The entire typability hierarchy at fixed context length. -/
theorem collapse_at_order (m : Tm) (n r : Nat) (hr : 1 ≤ r) :
    TypAt r n m ↔
      ∃ (W : List Kind) (Ξ : OCtx W) (C : Con W .star), Ξ.length = n ∧ Omega Ξ m C := by
  constructor
  · rintro ⟨W,Ξ,C,hn,_,h⟩
    exact ⟨W,Ξ,C,hn,h.omega⟩
  · rintro ⟨W,Ξ,C,rfl,h⟩
    obtain ⟨Δ,B,e,ht⟩ := collapse h
    rw [← e]
    exact ht.order_typable hr Target.singletonNames

theorem iterates_typable (r n i : Nat) (hi : 1 ≤ i) :
    TypAt i 0 (.ap (Tm.num n) (Tm.witness r)) := by
  obtain ⟨_,ht⟩ := uniform_iteration (Positive.witness r) normalHeight
  exact (collapse_at_order _ _ _ hi).mpr ⟨_,_,_,rfl,(ht n).ranked.omega⟩

/-- The same closed term distinguishes the binary fragment from System F.
Removing any one of the three instantiation options loses its typing. -/
theorem first_jump :
    let t := Tm.ap (.ap Tm.D Tm.D) Tm.K
    BinaryTypable t ∧ TypAt 1 0 t ∧ ¬ TypAt 0 0 t ∧
      ∀ (W : World) (Δ : Ctx W) (B : Ty W),
        (¬ Target.Proj Δ t B) ∧ (∀ b, ¬ Target.SingleProjection b Δ t B) := by
  have h := TwoExample.DDK
  have hg : Target.BinaryCtx (V := Target.OnlyBase) [] := by simp [Target.BinaryCtx]
  refine ⟨⟨_,_,hg,h.binary hg,h⟩,h.has.order_typable (Nat.le_refl 1) Target.singletonNames,
    ?_,fun _ _ _ => ⟨TwoRigid.no_DDK, fun _ => Target.SingleProjection.no_DDK⟩⟩
  rintro ⟨_,_,_,_,_,ht⟩
  exact Ranked.no_DDK ht

end FomegaCollapse
