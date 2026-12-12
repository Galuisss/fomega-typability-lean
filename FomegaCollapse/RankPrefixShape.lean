import FomegaCollapse.SpineNormal
import FomegaCollapse.RankTerm

/-! An unused outer binder has a body in the image of weakening. Skipping
such binders exposes the first live one, if any. -/

namespace FomegaCollapse.Ranked
open Spine

def Core {V : List Kind} (A : Con V .star) : Prop :=
  match A with
  | .all .. => False
  | _ => True

inductive VacPrefix : {V : List Kind} → Con V .star → Con V .star → Prop where
  | base {V} (A : Con V .star) : VacPrefix A A
  | add {V} {j : Kind} {A : Con V .star} {B : Con (j :: V) .star} :
      VacPrefix (A.ren KRen.wk) B → VacPrefix A (.all j B)

inductive LivePrefix : {V : List Kind} → Con V .star → Prop where
  | here {V} {j : Kind} {B : Con (j :: V) .star}
      (used : ¬ ∃ A : Con V .star, A.ren KRen.wk = B) : LivePrefix (.all j B)
  | skip {V} {j : Kind} {A : Con V .star} :
      LivePrefix A → LivePrefix (.all j (A.ren KRen.wk))

variable {V W : List Kind} {j : Kind} {r : Nat} {Γ : OCtx V} {t : Tm}
  {A B : Con V .star}

theorem Core.ren (h : Core A) (ρ : KRen V W) : Core (A.ren ρ) := by
  cases A <;> exact h

theorem VacPrefix.sub (h : VacPrefix A B) (s : KSub V W) :
    VacPrefix (A.sub s) (B.sub s) := by
  induction h generalizing W with
  | base => exact .base _
  | add _ ih =>
    apply VacPrefix.add
    rw [← Con.sub_wk]
    exact ih _

theorem VacPrefix.ren (h : VacPrefix A B) (ρ : KRen V W) :
    VacPrefix (A.ren ρ) (B.ren ρ) := by
  rw [Con.ren_eq_sub, Con.ren_eq_sub]
  exact h.sub _

theorem VacPrefix.nf (h : VacPrefix A B) : VacPrefix (Spine.nf A) (Spine.nf B) := by
  induction h with
  | base => exact .base _
  | add _ ih =>
    rw [nf_all]
    apply VacPrefix.add
    rwa [nf_ren] at ih

theorem VacPrefix.normal (h : VacPrefix A B) (e : Spine.nf B = B) : Spine.nf A = A := by
  induction h with
  | base => exact e
  | @add V i A B _ ih =>
    rw [nf_all] at e
    have eq := ih (by injection e)
    rw [nf_ren] at eq
    simpa only [Con.open_wk] using
      congrArg (fun T : Con (i::V) .star => T.openAt (Con.dummy V i)) eq

private theorem VacPrefix.origin (h : VacPrefix A B) (ρ : KRen W V) {C : Con W .star}
    (e : C.ren ρ = A) : ∃ D : Con W .star, D.ren ρ = B := by
  induction h generalizing W with
  | base => exact ⟨_,e⟩
  | @add V i A B _ ih =>
    subst A
    obtain ⟨D,hD⟩ := ih (KRen.lift ρ i) (C := C.ren KRen.wk)
      (by simp only [Con.ren_ren, KRen.lift, KRen.wk])
    exact ⟨.all i D, by rw [Con.ren, hD]⟩

theorem LivePrefix.no_vacuous (h : LivePrefix B) :
    ¬ ∃ A, Core A ∧ VacPrefix A B := by
  induction h with
  | here used =>
    rintro ⟨A,ha,hv⟩
    cases hv with
    | base => exact ha
    | add hv => exact used (hv.origin KRen.wk rfl)
  | @skip i B _ ih =>
    rintro ⟨A,ha,hv⟩
    cases hv with
    | base => exact ha
    | add hv =>
      have hh := hv.sub (KSub.first (Con.dummy V i))
      rw [← Con.openAt, ← Con.openAt, Con.open_wk, Con.open_wk] at hh
      exact ih ⟨A,ha,hh⟩

private theorem live_of_not_vacuous (n : Nat) (hn : height B < n)
    (h : ¬ ∃ A, Core A ∧ VacPrefix A B) : LivePrefix B := by
  induction n generalizing V B with
  | zero => omega
  | succ n ih =>
    cases B with
    | all i T =>
      by_cases hT : ∃ A : Con V .star, A.ren KRen.wk = T
      · obtain ⟨A,rfl⟩ := hT
        rw [height, ren_height] at hn
        apply LivePrefix.skip
        apply ih (by omega)
        rintro ⟨C,hc,hv⟩
        exact h ⟨C,hc,.add (hv.ren KRen.wk)⟩
      · exact .here hT
    | _ => exact False.elim (h ⟨_, by trivial, .base _⟩)

theorem livePrefix_iff : LivePrefix B ↔ ¬ ∃ A, Core A ∧ VacPrefix A B :=
  ⟨LivePrefix.no_vacuous, live_of_not_vacuous _ (Nat.lt_succ_self _)⟩

private theorem open_top (C : Con (j :: V) .star) :
    (C.ren (KRen.lift (KRen.wk (j := j)) j)).openAt (.var .top) = C := by
  rw [Con.openAt, Con.ren_sub]
  refine Eq.trans (congrArg (fun s => C.sub s) ?_) C.sub_id
  funext k x
  cases x <;> rfl

theorem VacPrefix.strip (h : VacPrefix A B) (ht : Ranked r Γ t B) : Ranked r Γ t A := by
  induction h with
  | base => exact ht
  | @add V i A B _ ih =>
    have hw := ht.wk i
    rw [Con.ren] at hw
    have he := Ranked.inst (.var .top) hw ht.fits.1
    rw [open_top] at he
    have ha := (ih he).sub _ (KSub.Fits.first (Con.dummy_fits V ht.fits.1))
    rwa [OCtx.open_wk, ← Con.openAt, Con.open_wk] at ha

end FomegaCollapse.Ranked
