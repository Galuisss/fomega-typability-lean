import FomegaCollapse.RankPrefixShape
import FomegaCollapse.Negative

/-! A repeated call to an operator with only vacuous prefix quantifiers
forces a return from its codomain to its domain. This also detects a live
binder before the declaration at the outer abstraction is specialized. -/

namespace FomegaCollapse.Ranked
open Tm Spine

variable {V W : List Kind} {Γ Δ : OCtx V} {Ξ : OCtx W} {r n i : Nat}
    {A B P Q T : Con V .star} {x t : Tm}

theorem VacPrefix.nf_sub (h : VacPrefix A (Spine.nf P)) (s : KSub V W) :
    VacPrefix (Spine.nf (A.sub s)) (Spine.nf (P.sub s)) := by
  rw [nf_eq ((conv_nf P).sub s)]
  exact (h.sub s).nf

theorem var_core (h : Ranked r Γ (.var i) T) (hu : Γ[i]? = some P)
    (ha : Core A) (hv : VacPrefix A (nf P)) : VacPrefix A (nf T) := by
  generalize he : Tm.var i = t at h
  induction h with
  | ap | lam => contradiction
  | var hx _ =>
    cases he
    rw [hu] at hx
    cases hx
    exact hv
  | @gen V Γ _ j C _ _ ih =>
    rw [nf_all]
    apply VacPrefix.add
    have hh := hv.ren (KRen.wk (j := j))
    rw [← nf_ren] at hh
    exact ih (by simp [OCtx.wk, hu]) (ha.ren KRen.wk) hh he
  | @inst V Γ _ j C b _ _ ih =>
    have hh := ih hu ha hv he
    rw [nf_all] at hh
    cases hh with
    | base => exact False.elim ha
    | add h' =>
      have hf := h'.nf_sub (KSub.first b)
      rw [← Con.openAt, Con.open_wk, hv.normal (nf_nf _)] at hf
      exact hf
  | conv _ e _ ih =>
    rw [← nf_eq e]
    exact ih hu ha hv he

private theorem fixed_result (h : Ranked r Γ (.ap (.var i) x) T)
    (hu : Γ[i]? = some P) (hv : VacPrefix (.arr A B) (nf P)) :
    Ranked r [B] (.var 0) T := by
  generalize he : Tm.ap (.var i) x = t at h
  induction h with
  | var | lam => contradiction
  | ap hf _ _ _ =>
    cases he
    have hh := hf.var_core hu (A := .arr A B) (by trivial) hv
    rw [nf_arr] at hh
    cases hh
    exact .conv (.var rfl (nf_fits hf.fits.2)) (conv_nf _).symm hf.fits.2
  | @gen V Γ _ j C _ hj ih =>
    apply Ranked.gen _ hj
    have hh := hv.ren (KRen.wk (j := j))
    rw [← nf_ren, Con.ren] at hh
    exact ih (by simp [OCtx.wk, hu]) hh he
  | inst b _ hb ih => exact .inst b (ih hu hv he) hb
  | conv _ e ht ih => exact .conv (ih hu hv he) e ht

private theorem post (h : Ranked r Γ t B) (k : Ranked r [B] (.var 0) A) :
    Ranked r Γ t A := by
  apply k.cut (s := fun _ => t)
  intro i T hi _
  cases i with
  | zero =>
    have he : B = T := by simpa using hi
    exact he ▸ h
  | succ i => simp at hi

private theorem no_return (h : Ranked r Γ (witness r) (.arr A B))
    (k : Ranked r [B] (.var 0) A) : False := by
  have hm : Ranked r [] (witness r) (.arr A B) := by
    apply Ranked.unrename (fun i => Γ.length + i) (Γ := Γ)
    · simpa only [witness, square, Tm.ren, seed_ren, tail_ren, Tm.up] using h
    · intro i C he
      simp at he
  apply witness_not_endAt r
  exact ⟨V,A,.lam (post hm.inv_lam k) h.fits.1⟩

private theorem no_vacuous_pair (hM : Ranked r Δ (witness r) P) (hu : Γ[i]? = some P)
    (ha : Core A) (hv : VacPrefix A (nf P))
    (ht : Ranked r Γ (.ap (.var i) (.ap (.var i) x)) T) : False := by
  obtain ⟨L,R,hf,hx⟩ := ht.inv_ap
  have h := hf.var_core hu ha hv
  rw [nf_arr] at h
  cases h
  have hm := hv.strip (hM.conv (conv_nf P) (nf_fits hM.fits))
  have hh := hx.fixed_result hu hv
  exact no_return hm (.conv hh (conv_nf L) (nf_fits hh.fits))

/-- The original declaration of h in λh x. hⁿ x has a live prefix binder,
even when the argument receives an instance of that declaration. -/
theorem active_parameter {s : KSub V W} (hs : KSub.Fits r s)
    (hM : Ranked r Ξ (witness r) (P.sub s))
    (h : Ranked r (P::Γ) (.lam (rep (.var 1) (.var 0) n)) Q) (hn : 2 ≤ n) :
    LivePrefix (nf P) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [livePrefix_iff]
  rintro ⟨A,ha,hv⟩
  obtain ⟨C,D,ht⟩ := h.body.forget
  obtain ⟨L,R,hf,_⟩ := ht.inv_ap
  have hh := hf.var_core (P := P) rfl ha hv
  rw [nf_arr] at hh
  cases hh
  have hv' := hv.nf_sub s
  rw [Con.sub, nf_arr] at hv'
  obtain ⟨G,_,ht'⟩ := (h.sub s hs).body.forget
  exact no_vacuous_pair hM (Γ := G::P.sub s::Γ.map (Con.sub s))
    (i := 1) (x := rep (.var 1) (.var 0) k) rfl (by trivial) hv' ht'

/-- At the application rule the assigned type of the witness has a
non-vacuous outer universal prefix in its β-normal form. -/
theorem active_prefix (hM : Ranked r Γ (witness r) P)
    (hN : Ranked r Γ (num n) (.arr P Q)) (hn : 2 ≤ n) : LivePrefix (nf P) := by
  exact active_parameter (s := KSub.identity) (fun ⦃_⦄ _ h => h)
    (by simpa using hM) hN.inv_lam hn

/-- The actual domain of a specialized numeral can be obtained by any
sequence of type rules following its abstraction. -/
theorem active_domain {B D : Con W .star}
    (hp : P.Fits r) (hd : Domain r P (.arr B D))
    (hM : Ranked r Ξ (witness r) B)
    (h : Ranked r (P::Γ) (.lam (rep (.var 1) (.var 0) n)) Q) (hn : 2 ≤ n) :
    LivePrefix (nf P) := by
  cases hd with
  | all e => exact False.elim e.arr_all
  | arr e s hs ea =>
    exact active_parameter hs (hM.conv (e.arr_inj.1.trans ea) (hp.sub hs)) h hn

end FomegaCollapse.Ranked
