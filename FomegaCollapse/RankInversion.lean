import FomegaCollapse.RankShape
import FomegaCollapse.Confluence
import FomegaCollapse.TermSteps

namespace FomegaCollapse
namespace Ranked

variable {V W : List Kind} {r i : Nat} {j : Kind} {Γ : OCtx V}
variable {A B C : Con V .star} {T : Con (j :: V) .star} {P : Con W .star}
variable {t u : Tm}

theorem Body.inst (h : Body r t Γ (.all j T)) {b : Con V j} (hb : b.Fits r) :
    Body r t Γ (T.openAt b) := by
  cases h with
  | arr e => exact False.elim e.symm.arr_all
  | @all _ _ _ k U e _ ht =>
    have hk := e.all_kind
    subst k
    have h' := (ht.conv e.all_inj.symm).sub (KSub.Fits.first hb)
    rwa [OCtx.open_wk] at h'

theorem body (h : Ranked r Γ (.lam t) A) : Body r t Γ A := by
  generalize he : Tm.lam t = v at h
  induction h with
  | var | ap => contradiction
  | lam ht ha => cases he; exact .arr (.refl _) ha ht
  | gen _ hj ih => exact .all (.refl _) hj (ih he)
  | inst b _ hb ih => exact (ih he).inst hb
  | conv _ e _ ih => exact (ih he).conv e

theorem inv_lam (h : Ranked r Γ (.lam t) (.arr A B)) : Ranked r (A::Γ) t B := by
  have ha := h.fits
  cases h.body with
  | arr e _ ht =>
    obtain ⟨e₁,e₂⟩ := e.arr_inj
    exact .conv (ht.changeDomain e₁ ha.1) e₂.symm ha.2
  | all e => exact False.elim e.arr_all

theorem Domain.inst (h : Domain r P (.all j T)) {b : Con V j} (hb : b.Fits r) :
    Domain r P (T.openAt b) := by
  cases h with
  | arr e => exact False.elim e.symm.arr_all
  | @all _ _ k U e ht =>
    have hk := e.all_kind
    subst k
    exact (ht.conv e.all_inj.symm).sub (KSub.Fits.first hb)

theorem var_domain (h : Ranked r Γ (.var i) A) (e : Γ[i]? = some B) (d : Domain r P B) :
    Domain r P A := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ =>
    cases he
    rw [e] at hx
    cases hx
    exact d
  | gen _ _ ih =>
    exact .all (.refl _) (ih (by simp [OCtx.wk,e]) (d.ren KRen.wk) he)
  | inst b _ hb ih => exact (ih e d he).inst hb
  | conv _ eq _ ih => exact (ih e d he).conv eq

theorem arg (h : Ranked r Γ (.ap (.var i) t) A) (e : Γ[i]? = some B)
    (d : Domain r P B) (hp : P.Fits r) :
    ∃ s : KSub W V, KSub.Fits r s ∧ Ranked r Γ t (P.sub s) := by
  obtain ⟨U,R,hf,hx⟩ := h.inv_ap
  cases hf.var_domain e d with
  | arr eq s hs e' => exact ⟨s,hs,.conv hx (.trans eq.arr_inj.1 e') (hp.sub hs)⟩
  | all eq => exact False.elim eq.arr_all

theorem leading {n : Nat} (h : Ranked r Γ (Nat.repeat Tm.lam n t) A) :
    n ≤ Spine.value A := by
  induction n generalizing V with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨W,Δ,B,hb,e⟩ := (body (t := Nat.repeat Tm.lam n t) h).spine
    rw [e]
    exact Nat.succ_le_succ (ih hb)

end Ranked

namespace Steps
variable {t u f g x y : Tm} {r : Nat}

private def Keeps (r : Nat) (t u : Tm) : Prop :=
  ∀ ⦃V : List Kind⦄ ⦃Γ : OCtx V⦄ ⦃A⦄, Ranked r Γ t A → Ranked r Γ u A

private theorem application (h : ∀ ⦃V : List Kind⦄ ⦃Γ : OCtx V⦄ ⦃A B⦄,
    Ranked r Γ f (.arr A B) → Ranked r Γ x A → Ranked r Γ t B) :
    Keeps r (.ap f x) t := by
  intro V Γ A ht
  generalize he : Tm.ap f x = v at ht
  induction ht with
  | lam | var => contradiction
  | ap hf hx => cases he; exact h hf hx
  | gen _ hj ih => exact .gen (ih he) hj
  | inst b _ hb ih => exact .inst b (ih he) hb
  | conv _ e ha ih => exact .conv (ih he) e ha

private theorem preserves (h : Steps t u) : Keeps r t u := by
  induction h with
  | refl => exact fun ⦃_ _ _⦄ ht => ht
  | trans _ _ ih jh => exact fun ⦃_ _ _⦄ ht => jh (ih ht)
  | ap _ _ ih jh => exact application (fun ⦃_ _ _ _⦄ hf hx => .ap (ih hf) (jh hx))
  | beta => exact application (fun ⦃_ _ _ _⦄ hf hx => hf.inv_lam.beta hx)
  | @lam t u _ ih =>
    intro V Γ A ht
    generalize he : Tm.lam t = v at ht
    induction ht with
    | ap | var => contradiction
    | lam hb ha => cases he; exact .lam (ih hb) ha
    | gen _ hj jh => exact .gen (jh he) hj
    | inst b _ hb jh => exact .inst b (jh he) hb
    | conv _ e ha jh => exact .conv (jh he) e ha

theorem ranked {V : List Kind} {Γ : OCtx V} {A}
    (h : Steps t u) (ht : Ranked r Γ t A) : Ranked r Γ u A := h.preserves ht

end Steps
end FomegaCollapse
