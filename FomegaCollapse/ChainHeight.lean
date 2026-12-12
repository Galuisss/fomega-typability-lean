import FomegaCollapse.TermSteps
import FomegaCollapse.Inversion

/-! Subject reduction and the height cost of the iterator chain in F₁. -/
namespace FomegaCollapse

open Tm
variable {V : World} {Γ : Ctx V} {A : Ty V} {t u : Tm} {k n : Nat}

private theorem preserve_ap {f x : Tm}
    (h : ∀ ⦃V : World⦄ ⦃Γ : Ctx V⦄ ⦃A B : Ty V⦄,
      Has Γ f (.arr A B) → Has Γ x A → Has Γ t B)
    (ht : Has Γ (.ap f x) A) : Has Γ t A := by
  generalize he : Tm.ap f x = v at ht
  induction ht with
  | var | lam => contradiction
  | ap hf hx _ _ => cases he; exact h hf hx
  | gen _ ih => exact .gen (ih he)
  | inst C _ ih => exact .inst C (ih he)

private theorem preserve_lam
    (h : ∀ ⦃V : World⦄ ⦃Γ : Ctx V⦄ ⦃A : Ty V⦄, Has Γ t A → Has Γ u A)
    (ht : Has Γ (.lam t) A) : Has Γ (.lam u) A := by
  generalize he : Tm.lam t = v at ht
  induction ht with
  | var | ap => contradiction
  | lam hb _ => cases he; exact .lam (h hb)
  | gen _ ih => exact .gen (ih he)
  | inst C _ ih => exact .inst C (ih he)

theorem Has.steps (ht : Has Γ t A) (h : Steps t u) : Has Γ u A := by
  induction h generalizing V with
  | refl => exact ht
  | trans _ _ ih jh => exact jh (ih ht)
  | ap _ _ ih jh => exact preserve_ap (fun _ _ _ _ f x => .ap (ih f) (jh x)) ht
  | lam _ ih => exact preserve_lam (fun _ _ _ h => ih h) ht
  | beta => exact preserve_ap (fun _ _ _ _ f x => f.inv_lam.beta x) ht

theorem Ty.open_wk_top (A : Ty (Next V k)) :
    (A.ren (Ren.lift Ren.wk k)).sub (Sub.openAt (Tpl.atom (Next.top (V := V)))) = A := by
  have h := Ty.ren_sub Sub.identity (Sub.openAt (Tpl.atom (Next.top (V := V) (k := k))))
    (Ren.lift Ren.wk k) (fun ⦃_⦄ x => x) (by
      intro i x
      cases x <;> exact Tpl.atom_ren _ _) A
  simpa only [Ty.sub_id, Ty.ren_id] using h.symm

theorem Has.expand {A : Ty (Next V k)} (ht : Has Γ t (.all k A)) :
    Has (Ctx.wk Γ k) t A := by
  have hh := ht.wk k
  simp only [Ty.ren] at hh
  have h := Has.inst (Tpl.atom Next.top) hh
  rwa [Ty.open_wk_top] at h

theorem Has.rep_height (ht : Has Γ (Nat.repeat Tm.lam n t) A) : n+1 ≤ A.ht := by
  induction A generalizing n with
  | app x a =>
    cases n with
    | zero => exact Ty.ht_pos _
    | succ n => exact False.elim (Has.body (t := Nat.repeat Tm.lam n t) ht)
  | arr B C ih jh =>
    cases n with
    | zero => exact Ty.ht_pos _
    | succ n =>
      have h := jh (n := n) ht.inv_lam
      simp only [Ty.ht]
      omega
  | all k B ih =>
    have h := ih ht.expand
    simp only [Ty.ht]
    omega

theorem Has.chain_tail_height {r : Nat} (ht : Has Γ (tail r (chain r n)) A) :
    Spine.tower (r+1) n + 2 ≤ A.ht := by
  obtain ⟨_,h⟩ := Steps.chain_tail r n
  exact (ht.steps h).rep_height

theorem Has.chainK_height (ht : Has Γ (.ap (chain 1 n) K) A) : 2^(2^n) ≤ A.ht := by
  have h : 2^(2^n) + 2 ≤ A.ht := Has.chain_tail_height (r := 1) (n := n) ht
  omega

end FomegaCollapse
