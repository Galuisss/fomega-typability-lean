import FomegaCollapse.JumpUses

/-! Urzyczyn's first jump. In System F a function accepted both as a
composable argument and at an instance inhabited by K has a fixed positive
increment in weighted right-spine length. Applying D doubles that increment. -/
namespace FomegaCollapse
namespace Jump
open Spine Ranked

variable {V W : List Kind} {Γ Δ : OCtx V} {F T P Q : Con V .star}
  {i δ : Nat} {t : Tm} {A : Con W .star}

/-- Inside the right D, the type of f can be used twice. One of its
instances accepts K, so the increment is uniform. -/
theorem increment {Ξ : OCtx W} {B : Con W .star} {s : KSub W V}
    (h : Ranked 0 (A :: Ξ) (.lam twice) B) (ha : A.Fits 0)
    (hk : Ranked 0 Δ Tm.K (A.sub s)) : ∃ δ, 0 < δ ∧ Gap A δ := by
  obtain ⟨_,_,ht⟩ := h.body.forget
  obtain ⟨_,_,hf,_⟩ := ht.inv_ap
  let ρ : Assignment W := fun ⦃_⦄ z => eval (s z) (zeros V)
  have hp : 0 < wt A ρ := by
    have e := eval_sub A s ρ (zeros V) (by intros; rfl)
    rw [wt,← e]
    exact lambda_pos hk
  have pos := use_head hf rfl ρ hp
  obtain ⟨a,b,c,d,e,f,le⟩ := pair ht ha pos ρ
  have grow : ∀ ⦃x y⦄, Edge A ρ x y → x < y :=
    fun ⦃_ _⦄ edge => k_grows hk (edge.sub s (zeros V) (by intros; rfl))
  obtain ⟨δ,hd,he⟩ := uniform ha ρ grow e f le
  exact ⟨δ,hd,ha,pos,he⟩

/-- In the left D, the first call of f is an application of the right D,
even if its result undergoes GEN and INST before the second call. -/
theorem first_call (h : Ranked 0 Γ (.ap (.var i) t) T) (e : Γ[i]? = some F)
    (d : Domain 0 A F) (hd : Ranked 0 Δ Tm.D F) (g : Gap A δ) :
    0 < value T ∧ ∀ ⦃ρ x y⦄, Edge T ρ x y → x + δ + δ ≤ y := by
  generalize he : Tm.ap (.var i) t = v at h
  induction h with
  | lam | var => contradiction
  | ap hf hx =>
    cases he
    have body := (use_term hf e hd).inv_lam
    cases hf.var_domain e d with
    | all eq => exact eq.arr_all.elim
    | arr eq s hs es =>
      have ea := eq_of_conv (.trans eq.arr_inj.1 es) hf.fits.1 (g.fits.sub hs)
      rw [ea] at body
      exact ⟨lambda_pos body,fun ⦃_ _ _⦄ edge => doubled body (g.sub hs) edge⟩
  | gen _ _ ih =>
    obtain ⟨pos,hg⟩ := ih (by simp [OCtx.wk,e]) (d.ren KRen.wk) (hd.wk _) he
    refine ⟨by rwa [value_all],?_⟩
    intro ρ x y edge
    cases edge with
    | all _ ed => exact hg ed
  | inst b ht _ ih =>
    obtain ⟨pos,hg⟩ := ih e d hd he
    exact ⟨Nat.lt_of_lt_of_le pos (inst_le ht.fits.2 b (zeros _)),
      fun ⦃_ _ _⦄ ed => hg (.inst ht.fits.2 pos b ed)⟩
  | conv ht hc hf ih =>
    rw [← eq_of_conv hc ht.fits hf]
    exact ih e d hd he

theorem conflict (hd : Ranked 0 Γ Tm.D F) (hk : Ranked 0 Δ Tm.K P)
    (h : Ranked 0 (P :: F :: Γ) twice Q) : False := by
  obtain ⟨W,r,A,B,ha,d,hb⟩ := hd.body.opening
  obtain ⟨s,hs,hx⟩ := h.arg rfl d ha
  obtain ⟨_,_,h₀⟩ := hx.arg rfl d ha
  obtain ⟨δ,pos,g⟩ := increment hb ha (use_term h₀ rfl hk)
  obtain ⟨hp,hg⟩ := first_call hx rfl d hd g
  obtain ⟨x,y,edge⟩ := Edge.exists _ (ha.sub hs) hp (zeros _)
  have e := (g.sub hs).eq edge
  have le := hg edge
  omega

/-- Open the type of D D while retaining the common assumption for the
two calls to its argument. -/
theorem shared (h : Ranked 0 Γ (.ap Tm.D Tm.D) T) :
    ∃ (W : List Kind) (Ξ : OCtx W) (P F Q : Con W .star),
      P.Fits 0 ∧ Domain 0 P T ∧ Ranked 0 Ξ Tm.D F ∧ Ranked 0 (P :: F :: Ξ) twice Q := by
  generalize he : Tm.ap Tm.D Tm.D = v at h
  induction h with
  | lam | var => contradiction
  | ap hf hx =>
    cases he
    obtain ⟨W,r,P,Q,hp,d,hb⟩ := hf.inv_lam.body.opening
    exact ⟨W,_,P,_,Q,hp,d,hx.ren r,hb⟩
  | gen _ _ ih =>
    obtain ⟨W,Ξ,P,F,Q,hp,d,hd,hb⟩ := ih he
    exact ⟨W,Ξ,P,F,Q,hp,.all (.refl _) d,hd,hb⟩
  | inst _ _ hs ih =>
    obtain ⟨W,Ξ,P,F,Q,hp,d,hd,hb⟩ := ih he
    exact ⟨W,Ξ,P,F,Q,hp,d.inst hs,hd,hb⟩
  | conv _ hc _ ih =>
    obtain ⟨W,Ξ,P,F,Q,hp,d,hd,hb⟩ := ih he
    exact ⟨W,Ξ,P,F,Q,hp,d.conv hc,hd,hb⟩

end Jump

/-- Church two applied to itself and then to K has no System F typing. -/
theorem Ranked.no_DDK {V : List Kind} {Γ : OCtx V} {T : Con V .star} :
    ¬ Ranked 0 Γ (.ap (.ap Tm.D Tm.D) Tm.K) T := by
  intro h
  obtain ⟨_,_,hf,hk⟩ := h.inv_ap
  obtain ⟨W,Ξ,P,F,Q,hp,d,hd,hb⟩ := Jump.shared hf
  cases d with
  | all e => exact e.arr_all.elim
  | arr e s hs es =>
    exact Jump.conflict (hd.sub s hs) (.conv hk (.trans e.arr_inj.1 es) (hp.sub hs))
      (hb.sub s hs)

end FomegaCollapse
