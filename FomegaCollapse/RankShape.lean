import FomegaCollapse.RankTerm
import FomegaCollapse.Spine

/-! Inversion keeps both the quantifier prefix and the substitutions used
when one variable is called at different types. -/
namespace FomegaCollapse
namespace Ranked

inductive Body (r : Nat) (t : Tm) : {V : List Kind} → OCtx V → Con V .star → Prop where
  | arr {V} {Γ : OCtx V} {T A B} :
      Con.Conv T (.arr A B) → A.Fits r → Ranked r (A :: Γ) t B → Body r t Γ T
  | all {V} {Γ : OCtx V} {T i A} :
      Con.Conv T (.all i A) → i.order ≤ r → Body r t (Γ.wk i) A → Body r t Γ T

/-- The domain under the leading quantifiers is an instance of P. -/
inductive Domain (r : Nat) {W} (P : Con W .star) :
    {V : List Kind} → Con V .star → Prop where
  | arr {V} {T A B : Con V .star} (e : T.Conv (.arr A B))
      (s : KSub W V) (hs : KSub.Fits r s) (ea : A.Conv (P.sub s)) : Domain r P T
  | all {V} {T : Con V .star} {i A} :
      T.Conv (.all i A) → Domain r P A → Domain r P T

variable {V W Z : List Kind} {r : Nat} {t f x : Tm} {Γ : OCtx V}
variable {A B T : Con V .star} {P : Con W .star}

theorem Body.conv (h : Body r t Γ A) (e : A.Conv T) : Body r t Γ T := by
  cases h with
  | arr d ha hb => exact .arr (.trans e.symm d) ha hb
  | all d hi hb => exact .all (.trans e.symm d) hi hb

theorem Body.sub (h : Body r t Γ A) {s : KSub V W} (hs : KSub.Fits r s) :
    Body r t (Γ.map (Con.sub s)) (A.sub s) := by
  induction h generalizing W with
  | arr e ha hb => exact .arr (e.sub s) (ha.sub hs) (hb.sub s hs)
  | all e hi _ ih =>
    refine .all (e.sub s) hi ?_
    simpa only [OCtx.sub_wk] using ih (hs.lift _)

theorem Domain.conv (h : Domain r P A) (e : A.Conv T) : Domain r P T := by
  cases h with
  | arr d s hs ea => exact .arr (.trans e.symm d) s hs ea
  | all d hb => exact .all (.trans e.symm d) hb

theorem Domain.sub (h : Domain r P A) {s : KSub V Z} (hs : KSub.Fits r s) :
    Domain r P (A.sub s) := by
  induction h generalizing Z with
  | arr e g hg ea =>
    refine .arr (e.sub s) _ (hg.comp hs) ?_
    simpa only [Con.sub_sub] using ea.sub s
  | all e _ ih => exact .all (e.sub s) (ih (hs.lift _))

theorem Domain.ren (h : Domain r P A) (ρ : KRen V Z) : Domain r P (A.ren ρ) := by
  rw [Con.ren_eq_sub]
  exact h.sub (s := ρ.toSub) (fun ⦃_⦄ _ h => h)

/-- Opening a prefix with fresh variables also records where its
uninstantiated domain came from. -/
theorem Body.opening (h : Body r t Γ A) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star),
      P.Fits r ∧ Domain r P A ∧ Ranked r (P :: Γ.map (Con.ren ρ)) t Q := by
  induction h with
  | @arr V Γ _ A B e ha hb =>
    let ρ : KRen V V := fun ⦃_⦄ y => y
    have hid : @Con.ren V V .star ρ = id := by
      funext U
      rw [Con.ren_eq_sub]
      exact U.sub_id
    refine ⟨V,ρ,A,B,ha,.arr e KSub.identity (fun ⦃_⦄ _ h => h) ?_,?_⟩
    · rw [Con.sub_id]; exact .refl _
    · rwa [hid, List.map_id]
  | all e _ _ ih =>
    obtain ⟨Z,ρ,P,Q,hP,hD,ht⟩ := ih
    refine ⟨Z,(fun ⦃_⦄ x => ρ (.old x)),P,Q,hP,.all e hD,?_⟩
    simpa only [OCtx.wk, List.map_map, Function.comp_def, Con.ren_ren, KRen.wk] using ht

/-- When a quantified result is unused, open its prefix at fixed closed
constructors, keeping the original kind context. -/
theorem Body.forget (h : Body r t Γ A) :
    ∃ P Q, Ranked r (P :: Γ) t Q := by
  induction h with
  | arr _ _ hb => exact ⟨_,_,hb⟩
  | @all V Γ T i A _ hi _ ih =>
    obtain ⟨P,Q,hb⟩ := ih
    have he := hb.sub _ (KSub.Fits.first (Con.dummy_fits V hi))
    rw [List.map_cons, OCtx.open_wk] at he
    exact ⟨_,_,he⟩

theorem Body.spine (h : Body r t Γ A) :
    ∃ (W : List Kind) (Δ : OCtx W) (B : Con W .star),
      Ranked r Δ t B ∧ Spine.value A = Spine.value B + 1 := by
  induction h with
  | arr e _ hb => exact ⟨_,_,_,hb,Spine.value_conv e⟩
  | all e _ _ ih =>
    obtain ⟨W,Δ,B,hb,h⟩ := ih
    exact ⟨W,Δ,B,hb,by rw [Spine.value_conv e, Spine.value_all,h]⟩

theorem inv_ap (h : Ranked r Γ (.ap f x) A) :
    ∃ P Q, Ranked r Γ f (.arr P Q) ∧ Ranked r Γ x P := by
  generalize he : Tm.ap f x = v at h
  induction h with
  | var | lam => contradiction
  | ap hf hx => cases he; exact ⟨_,_,hf,hx⟩
  | conv _ _ _ ih | inst _ _ _ ih => exact ih he
  | @gen V Γ m i A _ hi ih =>
    obtain ⟨P,Q,hf,hx⟩ := ih he
    have hd := KSub.Fits.first (Con.dummy_fits V hi)
    have h₁ := hf.sub _ hd
    have h₂ := hx.sub _ hd
    rw [OCtx.open_wk] at h₁ h₂
    exact ⟨_,_,h₁,h₂⟩

end Ranked
end FomegaCollapse
