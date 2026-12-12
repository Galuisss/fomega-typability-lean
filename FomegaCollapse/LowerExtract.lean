import FomegaCollapse.LowerFocus

/-! The rightmost argument of the continuation starts the chain. Each
preceding use substitutes a bounded constructor and squares the free input. -/

namespace FomegaCollapse
open Tm
variable {V : World} {H n i : Nat} {Γ : Ctx V} {A R : Ty V} {x : Tm}
namespace Lower

/-- Leave one object variable open for the input supplied by the next link. -/
theorem continuation (hh : 2 ≤ H) (w : Supply V) (hm : BHas H [] (witness 1) A)
    (e : Γ[i]? = some A) (h : BHas (H*H) Γ (rep (.var i) x (n+1)) R) :
    ∃ (W : World) (T C : Ty W),
      Root T R ∧ C.ht ≤ (H^5)^(n+1) ∧ Has [T] (body n) C := by
  induction n generalizing V with
  | zero =>
    obtain ⟨W,r,P,Q,hf,_,hs⟩ := h.open_ap
    obtain ⟨Z,⟨c⟩⟩ := read_probe hh (shifted w r) (hm.ren r)
      (by simp [List.getElem?_map,e]) hf
    exact ⟨Z,c.T,c.C,hs c.root,by simpa using c.bound,c.finish⟩
  | succ n ih =>
    obtain ⟨W,r,P,Q,hf,hx,hs⟩ := h.open_ap
    have hr : (Γ.map (Ty.ren r))[i]? = some (A.ren r) := by
      simp [List.getElem?_map,e]
    obtain ⟨Z,⟨c⟩⟩ := read_probe hh (shifted w r) (hm.ren r) hr hf
    obtain ⟨U,T,C,hroot,hbound,hb⟩ := ih (shifted w r) (hm.ren r) hr hx
    obtain ⟨s,hsb,hmove⟩ := c.move hroot
    refine ⟨Z,c.T,C.sub s,hs c.root,?_,?_⟩
    · rw [Nat.pow_succ (H^5) (n+1)]
      exact Nat.le_trans (Ty.ht_sub hsb C) (Nat.mul_le_mul_right _ hbound)
    · have step := (hb.sub s).single hmove
      rwa [body_square] at step

theorem closed_chain (hh : 2 ≤ H) (w : Supply V) (hm : BHas H [] (witness 1) A)
    (e : Γ[i]? = some A) (h : BHas (H*H) Γ (rep (.var i) x (n+2)) R) :
    ∃ (W : World) (C : Ty W),
      C.ht ≤ H^(5*(n+2)) ∧ Has [] (.ap (chain 1 n) K) C := by
  obtain ⟨W,r,P,Q,hf,hx,_⟩ := h.open_ap
  have hr : (Γ.map (Ty.ren r))[i]? = some (A.ren r) := by
    simp [List.getElem?_map,e]
  obtain ⟨Z,⟨c⟩⟩ := read_probe hh (shifted w r) (hm.ren r) hr hf
  obtain ⟨U,T,C,hroot,hbound,hb⟩ := continuation hh (shifted w r) (hm.ren r) hr hx
  obtain ⟨s,hsb,hseed⟩ := c.seed hroot
  refine ⟨Z,C.sub s,?_,?_⟩
  · rw [Nat.pow_mul, Nat.pow_succ (H^5) (n+1)]
    exact Nat.le_trans (Ty.ht_sub hsb C) (Nat.mul_le_mul_right _ hbound)
  · have step := (hb.sub s).single hseed
    rwa [body_seed] at step

theorem num_closed (n : Nat) : (num n).Below 0 := by
  change (rep (.var 1) (.var 0) n).Below 2
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact ⟨by simp [Tm.Below],ih⟩

theorem witness_closed : (witness 1).Below 0 := by
  simp [Tm.witness, Tm.Below, Tm.seed, Tm.tail, Tm.square, Tm.ren, Tm.D, Tm.K]

end Lower

open Lower

theorem BHas.chain_witness (h : BHas H Γ (.ap (num (n+2)) (witness 1)) A) :
    ∃ (W : World) (C : Ty W),
      C.ht ≤ H^(5*(n+2)) ∧ Has [] (.ap (chain 1 n) K) C := by
  let Z : World := fun i => Option (V i)
  let j : Ren V Z := fun ⦃_⦄ x => some x
  let w : Supply Z := fun _ => none
  have ht : BHas H [] (.ap (num (n+2)) (witness 1)) (A.ren j) :=
    (h.ren j).crop (n := 0) ⟨num_closed _,witness_closed⟩
  obtain ⟨P,Q,hf,hm⟩ := ht.view_ap w
  have hh := hf.ht
  have hp := P.ht_pos
  rw [Ty.ht] at hh
  have hH : 2 ≤ H := by omega
  have hu := hf.inv_lam hH (by simp)
  obtain ⟨_,_,hr⟩ := hu.view_lam w
  exact closed_chain hH w hm (i := 1) rfl hr

end FomegaCollapse
