import FomegaCollapse.Hierarchy
import FomegaCollapse.FirstRead

namespace FomegaCollapse

variable {V : List Kind} {Γ : OCtx V} {m : Tm} {A : Con V .star}

theorem Con.finite_order {k : Kind} (a : Con V k) : ∃ r, a.Fits r := by
  induction a with
  | var => exact ⟨_,Nat.le_refl _⟩
  | ap _ _ ih jh | arr _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨max r s,hr.mono (Nat.le_max_left ..),hs.mono (Nat.le_max_right ..)⟩
  | lam _ ih | all _ _ ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨_,Nat.le_max_left ..,hr.mono (Nat.le_max_right ..)⟩

theorem Omega.finite_order (h : Omega Γ m A) : ∃ r, Ranked r Γ m A := by
  induction h with
  | @var _ _ _ a hx =>
    obtain ⟨_,ha⟩ := a.finite_order
    exact ⟨_,.var hx ha⟩
  | ap _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨max r s,.ap (hr.mono (Nat.le_max_left ..)) (hs.mono (Nat.le_max_right ..))⟩
  | @lam _ _ _ a _ _ ih =>
    obtain ⟨_,ha⟩ := a.finite_order
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.lam (ht.mono (Nat.le_max_left ..)) (ha.mono (Nat.le_max_right ..))⟩
  | gen _ ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.gen (ht.mono (Nat.le_max_left ..)) (Nat.le_max_right ..)⟩
  | inst b _ ih =>
    obtain ⟨_,hb⟩ := b.finite_order
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.inst b (ht.mono (Nat.le_max_left ..)) (hb.mono (Nat.le_max_right ..))⟩
  | @conv _ _ _ _ b _ e ih =>
    obtain ⟨_,hb⟩ := b.finite_order
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.conv (ht.mono (Nat.le_max_left ..)) e (hb.mono (Nat.le_max_right ..))⟩

theorem endOmega_iff (m : Tm) : EndOmega m ↔ ∃ i, EndAt i m := by
  constructor
  · rintro ⟨V,A,h⟩
    obtain ⟨i,ht⟩ := h.finite_order
    exact ⟨i,V,A,ht⟩
  · rintro ⟨_,h⟩
    exact h.omega

/-- Typability at a fixed order, including all assumptions. -/
def TypAt (r n : Nat) (m : Tm) : Prop :=
  ∃ (K : List Kind) (Δ : OCtx K) (B : Con K .star),
    Δ.length = n ∧ (∀ a ∈ Δ, a.Fits r) ∧ Ranked r Δ m B

theorem Has.order_typable {W : World} {Δ : Ctx W} {B : Ty W} {r : Nat}
    (h : Has Δ m B) (hr : 1 ≤ r) (p : Target.Names W V) : TypAt r Δ.length m := by
  refine ⟨V,_,_,List.length_map _,?_,(h.toRanked p).mono hr⟩
  intro a ha
  obtain ⟨C,_,rfl⟩ := List.mem_map.mp ha
  exact (Target.read_fits p C).mono hr

end FomegaCollapse
