import FomegaCollapse.RankInversion
import FomegaCollapse.SpineBound

/-! A low-order endomorphism would allow the same substitution to be
iterated arbitrarily many times at a fixed type. -/
namespace FomegaCollapse
open Tm Spine

variable {V : List Kind} {A B : Con V .star} {m : Tm} {r : Nat}

theorem Tm.seed_ren (r : Nat) (ρ : Nat → Nat) : (seed r).ren ρ = seed r := by
  cases r <;> rfl

theorem Tm.tail_ren (r : Nat) (f : Tm) (ρ : Nat → Nat) :
    (tail r f).ren ρ = tail r (f.ren ρ) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [tail, ih, Tm.ren, seed_ren]; rfl

theorem Tm.seed_sub (r : Nat) (s : Nat → Tm) : (seed r).sub s = seed r := by
  cases r <;> rfl

theorem Tm.tail_sub (r : Nat) (f : Tm) (s : Nat → Tm) :
    (tail r f).sub s = tail r (f.sub s) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [tail, ih, Tm.sub, seed_sub]; rfl

namespace Negative

/-- All three judgments are in a single finite kind context. -/
structure Calls (r : Nat) (V : List Kind) where
  input : Con V .star
  output : Con V .star
  s : KSub V V
  z : KSub V V
  hs : KSub.Fits r s
  hz : KSub.Fits r z
  start : Ranked r [] (seed r) (input.sub z)
  step : Ranked r [input] (square (.var 0)) (input.sub s)
  finish : Ranked r [input] (tail r (.var 0)) output

private def keepSecond : Nat → Nat
  | 0 => 1
  | i+1 => i+3

private theorem second {P Q R : Con V .star}
    (h : Ranked r [Q,P,R] (m.ren keepSecond) B) : Ranked r [P] m B := by
  apply Ranked.unrename keepSecond h
  intro i T hi
  cases i with
  | zero => exact hi
  | succ i => simp [keepSecond] at hi

theorem extract (h : Ranked r [] (witness r) (.arr A A)) :
    ∃ W, Nonempty (Calls r W) := by
  obtain ⟨W,ρ,P,Q,hP,hd,hb⟩ := h.inv_lam.body.opening
  obtain ⟨U,_,ht⟩ := hb.body.forget
  obtain ⟨C,_,h₂,hfinish⟩ := ht.inv_ap
  obtain ⟨_,_,h₁,hmove⟩ := h₂.inv_ap
  obtain ⟨_,_,_,hseed⟩ := h₁.inv_ap
  have d := hd.ren ρ
  obtain ⟨z,hz,h₀⟩ := hseed.arg (i := 2) rfl d hP
  obtain ⟨s,hs,h₁⟩ := hmove.arg (i := 2) rfl d hP
  refine ⟨W,⟨P,C,s,z,hs,hz,?_,?_,?_⟩⟩
  · apply Ranked.unrename (fun i => i+3) (Γ := [U,P,A.ren ρ])
    · rw [seed_ren]
      exact h₀
    · intro i T hi
      simp at hi
  · exact second (Q := U) (R := A.ren ρ) h₁
  · apply second (Q := U) (R := A.ren ρ)
    rw [tail_ren]
    exact hfinish

theorem repeated (h : Ranked r [A] m B) {s : KSub V V} (hs : KSub.Fits r s) (n : Nat) :
    Ranked r [iterate s n A] m (iterate s n B) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.sub s hs

theorem Calls.run (c : Calls r V) (n : Nat) :
    Ranked r [] (chain r n) ((iterate c.s n c.input).sub c.z) := by
  induction n with
  | zero => exact c.start
  | succ n ih =>
    have ht := (repeated c.step c.hs n).sub c.z c.hz
    rw [iterate_sub] at ht
    exact ht.beta ih

theorem Calls.grow (c : Calls r V) (n : Nat) :
    tower (r+1) n + 1 ≤ value ((iterate c.s n c.output).sub c.z) := by
  have h := ((repeated c.finish c.hs n).sub c.z c.hz).beta (c.run n)
  rw [tail_sub] at h
  obtain ⟨b,red⟩ := Steps.chain_tail r n
  exact (red.ranked h).leading

theorem Calls.impossible (c : Calls r V) : False := by
  obtain ⟨a,b,h⟩ := bound c.finish.fits c.hs c.hz
  obtain ⟨n,e⟩ := exceed r a b
  exact Nat.not_le_of_gt e (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (c.grow n) (h n)))

end Negative

theorem witness_not_endAt (r : Nat) : ¬ EndAt r (witness r) := by
  rintro ⟨_,_,h⟩
  obtain ⟨_,⟨c⟩⟩ := Negative.extract h
  exact c.impossible

end FomegaCollapse
