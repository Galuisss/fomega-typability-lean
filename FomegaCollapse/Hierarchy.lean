import FomegaCollapse.Negative
import FomegaCollapse.Positive

namespace FomegaCollapse

/-- Endomorphism typability, allowing any finite context of constructor variables. -/
def EndOmega (m : Tm) : Prop :=
  ∃ (V : List Kind) (a : Con V .star), Omega [] m (.arr a a)

theorem EndAt.mono {i j : Nat} {m : Tm} (h : EndAt i m) (e : i ≤ j) : EndAt j m := by
  obtain ⟨V,A,ht⟩ := h
  exact ⟨V,A,ht.mono e⟩

theorem EndAt.omega {i : Nat} {m : Tm} (h : EndAt i m) : EndOmega m := by
  obtain ⟨V,A,ht⟩ := h
  exact ⟨V,A,ht.omega⟩

/-- The separating witness is closed and beta-normal, and its least
endomorphism order is exactly r+1. -/
theorem endomorphism_separation (r : Nat) :
    (Tm.witness r).Below 0 ∧ (Tm.witness r).Normal ∧
    EndAt (r+1) (Tm.witness r) ∧ ¬ EndAt r (Tm.witness r) :=
  ⟨Tm.witness_closed r, Tm.witness_normal r, Positive.witness_endAt r, witness_not_endAt r⟩

theorem witness_exact_order (r i : Nat) : EndAt i (Tm.witness r) ↔ r < i := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => witness_not_endAt r (h.mono e))
  · exact fun e => (Positive.witness_endAt r).mono e

theorem strict_hierarchy (i j : Nat) (h : i < j) :
    (∀ m, EndAt i m → EndAt j m) ∧
    ∃ m, m.Below 0 ∧ m.Normal ∧ EndAt j m ∧ ¬ EndAt i m :=
  ⟨fun _ t => t.mono (Nat.le_of_lt h), Tm.witness i, Tm.witness_closed i,
    Tm.witness_normal i, (witness_exact_order i j).mpr h, witness_not_endAt i⟩

theorem strict_omega (i : Nat) :
    (∀ m, EndAt i m → EndOmega m) ∧
    ∃ m, m.Below 0 ∧ m.Normal ∧ EndOmega m ∧ ¬ EndAt i m :=
  ⟨fun _ t => t.omega, Tm.witness i, Tm.witness_closed i, Tm.witness_normal i,
    (Positive.witness_endAt i).omega, witness_not_endAt i⟩

end FomegaCollapse
