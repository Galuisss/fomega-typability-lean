import FomegaCollapse.JumpEdge

/-! Tracking an occurrence of a variable through a Curry derivation. -/
namespace FomegaCollapse.Jump
open Spine

variable {V W : List Kind} {Γ Δ : OCtx V} {i j : Nat} {A B T : Con V .star}
  {ρ : Assignment V} {x y : Nat}

theorem wt_wk (T : Con V .star) (ρ : Assignment V) {k : Kind} (n : Dom k) :
    wt (T.ren KRen.wk) (bind ρ n) = wt T ρ :=
  eval_ren T KRen.wk ρ (bind ρ n) (by intros; rfl)

theorem use_term {t : Tm} (h : Ranked 0 Γ (.var i) T) (e : Γ[i]? = some A)
    (ht : Ranked 0 Δ t A) : Ranked 0 Δ t T := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ => cases he; rw [e] at hx; cases hx; exact ht
  | gen _ hj ih => exact .gen (ih (by simp [OCtx.wk,e]) (ht.wk _) he) hj
  | inst b _ hb ih => exact .inst b (ih e ht he) hb
  | conv _ hc hf ih => exact .conv (ih e ht he) hc hf

theorem use_weight (h : Ranked 0 Γ (.var i) T) (e : Γ[i]? = some A)
    (ρ : Assignment V) : wt A ρ ≤ wt T ρ := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ => cases he; rw [e] at hx; cases hx; exact Nat.le_refl _
  | @gen W Γ t k T ht _ ih =>
    have h := ih (A := A.ren KRen.wk) (by simp [OCtx.wk,e]) (bind ρ (zero k)) he
    rw [wt_wk] at h
    exact h
  | inst b ht _ ih => exact Nat.le_trans (ih e ρ he) (inst_le ht.fits.2 b ρ)
  | conv _ hc _ ih => exact Nat.le_trans (ih e ρ he) (Nat.le_of_eq (eval_conv hc ρ))

/-- A free atomic head stays free under GEN and INST. -/
private theorem use_atomic (h : Ranked 0 Γ (.var i) T) (e : Γ[i]? = some A)
    (hz : value A = 0) (ρ : Assignment V) (hp : 0 < wt A ρ) : value T = 0 := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ => cases he; rw [e] at hx; cases hx; exact hz
  | @gen W Γ t k T ht _ ih =>
    rw [value_all]
    exact ih (A := A.ren KRen.wk) (by simp [OCtx.wk,e]) (by rwa [value_ren])
      (bind ρ (zero k)) (by rwa [wt_wk]) he
  | @inst W Γ t k T b ht _ ih =>
    have h := ih e hz ρ hp he
    subst t
    have high := Nat.lt_of_lt_of_le hp (use_weight ht e ρ)
    rw [value_all] at h
    change 0 < wt T (bind ρ (zero k)) at high
    change eval (T.openAt b) (zeros W) = (0 : Nat)
    rw [eval_open]
    change wt T (bind (zeros W) (eval b (zeros W))) = 0
    rcases linear T ht.fits.2 with g | ⟨z,g⟩
    · rw [g,h]
    rw [g,h]
    cases z with
    | old => rfl
    | top =>
      rw [g,h] at high
      exact (Nat.lt_irrefl 0 high).elim
  | conv _ hc _ ih => rw [← value_conv hc]; exact ih e hz ρ hp he

theorem use_head (h : Ranked 0 Γ (.var i) (.arr B T)) (e : Γ[i]? = some A)
    (ρ : Assignment V) (hp : 0 < wt A ρ) : 0 < value A := by
  cases Nat.eq_zero_or_pos (value A) with
  | inl hz => exact (Nat.succ_ne_zero _ (use_atomic h e hz ρ hp)).elim
  | inr h => exact h

theorem use_edge (h : Ranked 0 Γ (.var i) T) (e : Γ[i]? = some A)
    (ha : A.Fits 0) (hp : 0 < value A) (hed : Edge T ρ x y) : Edge A ρ x y := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ => cases he; rw [e] at hx; cases hx; exact hed
  | gen _ _ ih =>
    cases hed with
    | all n hed =>
      exact Edge.unwk ha hp (ih (by simp [OCtx.wk,e]) (ha.ren KRen.wk)
        (by rwa [value_ren]) hed he)
  | inst b ht _ ih =>
    subst_vars
    have high := Nat.lt_of_lt_of_le hp (use_weight ht e (zeros _))
    exact ih e ha hp (.inst ht.fits.2 high b hed) rfl
  | conv ht hc hf ih =>
    rw [← eq_of_conv hc ht.fits hf] at hed
    exact ih e ha hp hed he

/-- Bounds for one call survive a polymorphic change of its result. -/
theorem call (h : Ranked 0 Γ (.ap (.var i) (.var j)) T)
    (e : Γ[i]? = some A) (f : Γ[j]? = some B)
    (ha : A.Fits 0) (hp : 0 < value A) (ρ : Assignment V) :
    ∃ x y, Edge A ρ x y ∧ wt B ρ ≤ x ∧ y ≤ wt T ρ := by
  generalize he : Tm.ap (.var i) (.var j) = v at h
  induction h with
  | lam | var => contradiction
  | ap hf hx =>
    cases he
    exact ⟨_,_,use_edge hf e ha hp (.arr _ _ _),use_weight hx f ρ,Nat.le_refl _⟩
  | @gen W Γ t k T ht _ ih =>
    obtain ⟨x,y,ed,l,u⟩ := ih (A := A.ren KRen.wk) (B := B.ren KRen.wk)
      (by simp [OCtx.wk,e]) (by simp [OCtx.wk,f]) (ha.ren _) (by rwa [value_ren])
      (bind ρ (zero k)) he
    rw [wt_wk] at l
    exact ⟨x,y,.unwk ha hp ed,l,u⟩
  | inst b ht _ ih =>
    obtain ⟨x,y,ed,l,u⟩ := ih e f ha hp ρ he
    exact ⟨x,y,ed,l,Nat.le_trans u (inst_le ht.fits.2 b ρ)⟩
  | conv _ hc _ ih =>
    obtain ⟨x,y,ed,l,u⟩ := ih e f ha hp ρ he
    exact ⟨x,y,ed,l,Nat.le_trans u (Nat.le_of_eq (eval_conv hc ρ))⟩


theorem peel {k : Kind} {T : Con (k :: V) .star} {t : Tm}
    (h : Ranked 0 Γ t (.all k T)) : Ranked 0 (Γ.wk k) t T := by
  have hw := h.wk k
  rw [Con.ren] at hw
  have he := Ranked.inst (.var .top) hw h.fits.1
  have e : (T.ren (KRen.lift (KRen.wk (j := k)) k)).openAt (.var .top) = T := by
    rw [Con.openAt,Con.ren_sub]
    refine Eq.trans (congrArg (fun s => T.sub s) ?_) T.sub_id
    funext j z
    cases z <;> rfl
  rwa [e] at he

theorem lambda_pos {t : Tm} (h : Ranked 0 Γ (.lam t) T) : 0 < value T := by
  obtain ⟨_,_,_,_,e⟩ := h.body.spine
  rw [e]
  exact Nat.zero_lt_succ _

private theorem k_return (h : Ranked.Body 0 (.var 1) Γ T) (e : Γ[0]? = some A)
    (ρ : Assignment V) : wt A ρ < wt T ρ := by
  induction h with
  | arr hc _ ht =>
    have le := use_weight ht (by simpa using e : (_ :: _)[1]? = some A) ρ
    unfold wt
    rw [eval_conv hc]
    exact Nat.lt_succ_of_le le
  | @all W Γ T k B hc _ _ ih =>
    have ne := ih (A := A.ren KRen.wk) (by simp [OCtx.wk,e]) (bind ρ (zero k))
    rw [wt_wk] at ne
    unfold wt
    rw [eval_conv hc]
    exact ne

theorem k_grows (h : Ranked 0 Γ Tm.K T) (ed : Edge T ρ x y) : x < y := by
  induction ed with
  | arr X Y ρ => exact k_return h.inv_lam.body rfl ρ
  | all _ _ ih => exact ih (peel h)

structure Gap (A : Con V .star) (δ : Nat) : Prop where
  fits : A.Fits 0
  pos : 0 < value A
  eq : ∀ ⦃ρ x y⦄, Edge A ρ x y → y = x + δ

variable {δ : Nat}

theorem Gap.sub (g : Gap A δ) {s : KSub V W} (hs : KSub.Fits 0 s) :
    Gap (A.sub s) δ := by
  refine ⟨g.fits.sub hs,?_,?_⟩
  · obtain ⟨x,y,ed⟩ := Edge.exists A g.fits g.pos (fun ⦃_⦄ z => eval (s z) (zeros W))
    exact (ed.sub s (zeros W) (by intros; rfl)).pos
  · intro ρ x y ed
    exact g.eq (Edge.unsub (ρ := fun ⦃_⦄ z => eval (s z) ρ)
      g.fits g.pos s (by intros; rfl) ed)

theorem Gap.ren (g : Gap A δ) (r : KRen V W) : Gap (A.ren r) δ := by
  rw [Con.ren_eq_sub]
  exact g.sub (s := r.toSub) (fun ⦃_⦄ _ h => h)

abbrev twice : Tm := .ap (.var 1) (.ap (.var 1) (.var 0))

theorem pair (h : Ranked 0 (B :: A :: Γ) twice T) (ha : A.Fits 0)
    (hp : 0 < value A) (ρ : Assignment V) :
    ∃ a b c d, Edge A ρ a b ∧ Edge A ρ c d ∧ b ≤ c := by
  obtain ⟨_,_,hf,hx⟩ := h.inv_ap
  obtain ⟨a,b,e,_,u⟩ := call hx rfl rfl ha hp ρ
  exact ⟨a,b,_,_,e,use_edge hf rfl ha hp (.arr _ _ ρ),u⟩

theorem compose (h : Ranked 0 Γ twice T) (e : Γ[1]? = some A) (f : Γ[0]? = some B)
    (g : Gap A δ)
    (ρ : Assignment V) : wt B ρ + δ + δ ≤ wt T ρ := by
  generalize he : twice = v at h
  induction h with
  | lam | var => contradiction
  | ap hf hx =>
    cases he
    have h₂ := g.eq (use_edge hf e g.fits g.pos (.arr _ _ ρ))
    obtain ⟨a,b,e,l,u⟩ := call hx e f g.fits g.pos ρ
    have h₁ := g.eq e
    omega
  | @gen W Γ t k T ht _ ih =>
    have le := ih (A := A.ren KRen.wk) (B := B.ren KRen.wk)
      (by simp [OCtx.wk,e]) (by simp [OCtx.wk,f]) (g.ren _) (bind ρ (zero k)) he
    rw [wt_wk] at le
    exact le
  | inst b ht _ ih =>
    exact Nat.le_trans (ih e f g ρ he) (inst_le ht.fits.2 b ρ)
  | conv _ hc _ ih => exact Nat.le_trans (ih e f g ρ he) (Nat.le_of_eq (eval_conv hc ρ))

theorem doubled (h : Ranked 0 (A :: Γ) (.lam twice) T) (g : Gap A δ)
    (e : Edge T ρ x y) : x + δ + δ ≤ y := by
  induction e with
  | arr X Y ρ => exact compose h.inv_lam rfl rfl g ρ
  | all _ _ ih => exact ih (peel h) (g.ren KRen.wk)

end FomegaCollapse.Jump
