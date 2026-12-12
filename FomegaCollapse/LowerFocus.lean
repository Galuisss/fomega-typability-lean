import FomegaCollapse.LowerUse
import FomegaCollapse.QuantInv

/-! A single use of the iteration parameter. The domain of a continuation
opening is retained under all its subsequent instances. -/

namespace FomegaCollapse
open Tm
variable {V W U : World} {H i : Nat} {Γ : Ctx V} {m x : Tm} {P Q A : Ty V}

theorem BOrigin.ren_empty (h : BOrigin H [] m A) (r : Ren V W) :
    BOrigin H [] m (A.ren r) := by
  let s : Sub V W := fun ⦃_⦄ x => Tpl.atom (r x)
  have e := Ty.ren_sub Sub.identity s (fun ⦃_⦄ x => x) r
    (by intro i x; exact Tpl.atom_ren _ _) A
  rw [Ty.sub_id, Ty.ren_id] at e
  rw [e]
  exact h.sub s

theorem Has.var_origin (h : Has Γ (.var i) A) (e : Γ[i]? = some P)
    (ho : BOrigin H [] m P) : BOrigin H [] m A := by
  generalize eq : Tm.var i = y at h
  induction h with
  | ap | lam => contradiction
  | var hx =>
    cases eq
    rw [e] at hx
    cases hx
    exact ho
  | gen _ ih =>
    exact ih (by simp [Ctx.wk, e]) (ho.ren_empty Ren.wk) eq
  | inst C _ ih =>
    have hh := ih e ho eq
    rw [BOrigin] at hh
    exact hh.sub (Sub.openAt C)

theorem BHas.crop (ht : BHas H Γ m A) {n : Nat} (h : m.Below n) :
    BHas H (Γ.take n) m A := by
  induction ht generalizing n with
  | @var _ _ i _ e ha =>
    have hi : i < n := h
    exact BHas.var (by simp [hi, e]) ha
  | ap _ _ ih jh =>
    rw [Tm.Below] at h
    exact .ap (ih h.1) (jh h.2)
  | lam _ ha ih => exact .lam (ih (n := n+1) h) ha
  | gen _ ha ih =>
    apply BHas.gen _ ha
    simpa only [Ctx.wk, List.map_take] using ih h
  | inst C _ ha ih => exact .inst C (ih h) ha

namespace Lower

theorem head_step (hh : 2 ≤ H) (w : Supply V) (e : Γ[i]? = some A)
    (h : BHas H Γ (.ap (.var i) x) P) {R : Ty U} (hr : Root R A) :
    ∃ s : Sub U V, Sub.Bd s H ∧ Has Γ x (R.sub s) := by
  obtain ⟨L, _, hf, hx⟩ := h.view_ap w
  obtain ⟨s, _, rfl⟩ := hf.has.var_root _ e hr
  exact ⟨_, Sub.trim_bd s hh, by rw [Ty.sub_trim R hx.ht]; exact hx.has⟩

/-- A probe is what one use of the witness contributes to its continuation. -/
structure Probe (H : Nat) (P Q : Ty V) (W : World) where
  T : Ty W
  C : Ty W
  root : Root T Q
  bound : C.ht ≤ H
  seed : ∀ {U : World} {R : Ty U}, Root R P →
    ∃ s : Sub U W, Sub.Bd s H ∧ Has [] D (R.sub s)
  move : ∀ {U : World} {R : Ty U}, Root R P →
    ∃ s : Sub U W, Sub.Bd s H ∧ Has [T] (square (.var 0)) (R.sub s)
  finish : Has [T] (.ap (.var 0) K) C

theorem two_pow (h : 2 ≤ H) {n : Nat} (hn : 1 ≤ n) : 2 ≤ H^n :=
  Nat.le_trans h (by simpa using Nat.pow_le_pow_right (show 0 < H by omega) hn)

theorem read_probe (hh : 2 ≤ H) (w : Supply V) (hm : BHas H [] (witness 1) A)
    (e : Γ[i]? = some A) (hf : BHas (H*H) Γ (.var i) (.arr P Q)) :
    ∃ W, Nonempty (Probe (H^5) P Q W) := by
  have ho := hf.has.var_origin e hm.origin
  have he := hf.ht
  rw [Ty.ht] at he
  have hh' : 2 ≤ H * H := by simpa only [Nat.pow_two] using two_pow hh (n := 2) (by decide)
  have hp : P.ht ≤ H*H := by omega
  have hq : Q.ht ≤ H*H := by omega
  have h₁ := ho.inv_lam hh' (by simp) hp hq
  obtain ⟨W, r, T, R, root, h₂⟩ := h₁.origin.open_lam hh' (by simpa using hp) hq
  have hpow : H * (H * H) * (H * H) = H ^ 5 := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [hpow] at h₂
  have vw := shifted w r
  obtain ⟨Y, _, hb⟩ := h₂.view_lam vw
  obtain ⟨Cf, _, h₃, hfinish⟩ := hb.view_ap vw
  obtain ⟨_, _, h₄, hmove⟩ := h₃.view_ap vw
  obtain ⟨_, _, _, hseed⟩ := h₄.view_ap vw
  refine ⟨W, ⟨T, Cf, root, hfinish.ht, ?_, ?_, finish_only hfinish.has⟩⟩
  · intro U S hr
    obtain ⟨s, hs, hd⟩ := head_step (two_pow hh (by decide)) vw
      (i := 2) rfl hseed (hr.ren r)
    exact ⟨s,hs,hd.crop (n := 0) (by simp [Tm.seed, Tm.D, Tm.Below])⟩
  · intro U S hr
    obtain ⟨s, hs, hd⟩ := head_step (two_pow hh (by decide)) vw
      (i := 2) rfl hmove (hr.ren r)
    exact ⟨s,hs,square_only hd⟩

end Lower
end FomegaCollapse
