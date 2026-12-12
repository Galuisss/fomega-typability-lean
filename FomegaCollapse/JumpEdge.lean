import FomegaCollapse.RankInversion
import FomegaCollapse.SpineNormal

/-! Weighted right spines of System F types. An edge records the two
weights on the first arrow below a freely instantiated quantifier prefix. -/
namespace FomegaCollapse.Jump
open Spine

variable {V W : List Kind} {i : Kind} {A B : Con V .star}
  {ρ : Assignment V} {τ : Assignment W} {x y : Nat}

abbrev wt (A : Con V .star) (ρ : Assignment V) : Nat := eval A ρ

theorem eq_of_conv (e : A.Conv B) (ha : A.Fits 0) (hb : B.Fits 0) : A = B :=
  normal_unique e (safe_of_fits ha) (safe_of_fits hb)

abbrev coord (ρ : Assignment V) (z : KVar V .star) : Nat := ρ z

theorem linear {V : List Kind} (A : Con V .star) (h : A.Fits 0) :
    (∀ ρ, wt A ρ = value A) ∨
    ∃ z : KVar V .star, ∀ ρ, wt A ρ = value A + coord ρ z := by
  cases A with
  | var z => exact .inr ⟨z,by intro ρ; exact (Nat.zero_add (ρ z)).symm⟩
  | ap f a =>
    have e := h.1.order
    simp only [Kind.order] at e
    omega
  | arr X Y =>
    rcases linear Y h.2 with e | ⟨z,e⟩
    · exact .inl fun ρ => congrArg Nat.succ (e ρ)
    · refine .inr ⟨z,fun ρ => ?_⟩
      change wt Y ρ + 1 = value Y + 1 + coord ρ z
      rw [e]
      omega
  | all j T =>
    rw [value_all]
    rcases linear T h.2 with e | ⟨z,e⟩
    · exact .inl fun ρ => e (bind ρ (zero j))
    · cases z with
      | top => exact .inl fun ρ => e (bind ρ (zero .star))
      | old z => exact .inr ⟨z,fun ρ => e (bind ρ (zero j))⟩

theorem inst_le {T : Con (i :: V) .star} (ht : T.Fits 0) (b : Con V i)
    (ρ : Assignment V) : wt (.all i T) ρ ≤ wt (T.openAt b) ρ := by
  unfold wt
  rw [eval_open]
  change wt T (bind ρ (zero i)) ≤ wt T (bind ρ (eval b ρ))
  rcases linear T ht with e | ⟨z,e⟩
  · rw [e,e]; exact Nat.le_refl _
  rw [e,e]
  cases z with
  | top => exact Nat.add_le_add_left (Nat.zero_le _) _
  | old => exact Nat.le_refl _

inductive Edge : {V : List Kind} → Con V .star → Assignment V → Nat → Nat → Prop where
  | arr {V : List Kind} (X Y : Con V .star) (ρ : Assignment V) : Edge (.arr X Y) ρ (wt X ρ) (wt Y ρ)
  | all {V : List Kind} {i : Kind} {T : Con (i :: V) .star} {ρ : Assignment V} {x y : Nat} (n : Dom i) :
      Edge T (bind ρ n) x y → Edge (.all i T) ρ x y

theorem Edge.pos (h : Edge A ρ x y) : 0 < value A := by
  induction h with
  | arr => exact Nat.zero_lt_succ _
  | all _ _ ih => rwa [value_all]

theorem Edge.exists {V : List Kind} (A : Con V .star) (ha : A.Fits 0) (hp : 0 < value A)
    (ρ : Assignment V) : ∃ x y, Edge A ρ x y := by
  cases A with
  | var z => exact (Nat.lt_irrefl 0 hp).elim
  | ap f a =>
    have e := ha.1.order
    simp only [Kind.order] at e
    omega
  | arr X Y => exact ⟨_,_,.arr X Y ρ⟩
  | all i T =>
    rw [value_all] at hp
    obtain ⟨x,y,h⟩ := Edge.exists T ha.2 hp (bind ρ (zero i))
    exact ⟨_,_,.all _ h⟩

theorem Edge.sub (h : Edge A ρ x y) (s : KSub V W) (τ : Assignment W)
    (e : ∀ ⦃k⦄ (z : KVar V k), eval (s z) τ = ρ z) : Edge (A.sub s) τ x y := by
  induction h generalizing W with
  | arr X Y ρ =>
    rw [Con.sub,wt,wt,← eval_sub X s ρ τ e,← eval_sub Y s ρ τ e]
    exact .arr _ _ _
  | all n _ ih =>
    refine .all n (ih (s.lift _) (bind τ n) ?_)
    intro k z
    cases z with
    | top => rfl
    | old z => exact (eval_ren (s z) KRen.wk τ (bind τ n) (by intros; rfl)).trans (e z)

theorem Edge.unsub {V W : List Kind} {A : Con V .star} {ρ : Assignment V} {τ : Assignment W} (ha : A.Fits 0) (hp : 0 < value A) (s : KSub V W)
    (e : ∀ ⦃k⦄ (z : KVar V k), eval (s z) τ = ρ z)
    (h : Edge (A.sub s) τ x y) : Edge A ρ x y := by
  cases A with
  | var z => exact (Nat.lt_irrefl 0 hp).elim
  | ap f a =>
    have e := ha.1.order
    simp only [Kind.order] at e
    omega
  | arr X Y =>
    rw [Con.sub] at h
    cases h
    rw [wt,wt,eval_sub X s ρ τ e,eval_sub Y s ρ τ e]
    exact .arr _ _ _
  | all i T =>
    rw [value_all] at hp
    rw [Con.sub] at h
    cases h with
    | all n h =>
      refine .all n (Edge.unsub ha.2 hp (s.lift i) ?_ h)
      intro k z
      cases z with
      | top => rfl
      | old z => exact (eval_ren (s z) KRen.wk τ (bind τ n) (by intros; rfl)).trans (e z)

theorem Edge.wk (h : Edge A ρ x y) (n : Dom i) :
    Edge (A.ren KRen.wk) (bind ρ n) x y := by
  rw [Con.ren_eq_sub]
  exact h.sub _ _ (by intros; rfl)

theorem Edge.unwk (ha : A.Fits 0) (hp : 0 < value A) {n : Dom i}
    (h : Edge (A.ren KRen.wk) (bind ρ n) x y) : Edge A ρ x y := by
  rw [Con.ren_eq_sub] at h
  exact Edge.unsub ha hp _ (by intros; rfl) h

theorem Edge.inst {T : Con (i :: V) .star} (ht : T.Fits 0) (hp : 0 < value (.all i T))
    (b : Con V i) (h : Edge (T.openAt b) ρ x y) : Edge (.all i T) ρ x y := by
  rw [value_all] at hp
  exact .all (eval b ρ) (Edge.unsub ht hp (KSub.first b) (by intro j z; cases z <;> rfl) h)


/-- A fresh prefix is just an extension of the environment. -/
private theorem presentation {V : List Kind} (A : Con V .star) (ha : A.Fits 0)
    (hp : 0 < value A) :
    ∃ (W : List Kind) (r : KRen V W) (X Y : Con W .star), X.Fits 0 ∧ Y.Fits 0 ∧
      ∀ ρ x y, Edge A ρ x y ↔ ∃ σ : Assignment W,
        (∀ ⦃k⦄ (z : KVar V k), σ (r z) = ρ z) ∧ wt X σ = x ∧ wt Y σ = y := by
  cases A with
  | var z => exact (Nat.lt_irrefl 0 hp).elim
  | ap f a =>
    have e := ha.1.order
    simp only [Kind.order] at e
    omega
  | arr X Y =>
    refine ⟨V,fun ⦃_⦄ z => z,X,Y,ha.1,ha.2,fun ρ x y => ⟨?_,?_⟩⟩
    · intro h
      cases h
      exact ⟨ρ,by intros; rfl,rfl,rfl⟩
    · rintro ⟨σ,e,rfl,rfl⟩
      have eq : σ = ρ := by funext k z; exact e z
      rw [eq]
      exact .arr _ _ _
  | all i T =>
    rw [value_all] at hp
    obtain ⟨W,r,X,Y,hx,hy,h⟩ := presentation T ha.2 hp
    refine ⟨W,fun ⦃_⦄ z => r (.old z),X,Y,hx,hy,fun ρ x y => ⟨?_,?_⟩⟩
    · intro he
      cases he with
      | all n e =>
        obtain ⟨σ,u,ex,ey⟩ := (h _ _ _).mp e
        exact ⟨σ,fun ⦃_⦄ z => u (.old z),ex,ey⟩
    · rintro ⟨σ,e,ex,ey⟩
      refine .all (σ (r .top)) ((h _ _ _).mpr ⟨σ,?_,ex,ey⟩)
      intro k z
      cases z with
      | top => rfl
      | old z => exact e z

open Classical in
private noncomputable def change (σ : Assignment W) (z : KVar W .star) (n : Nat) :
    Assignment W
  | .star, w => if w = z then n else coord σ w
  | .arr _ _, w => σ w

/-- If the first arrow always increases weight at one valuation and can
be composed there, its increment is constant at every valuation. -/
theorem uniform (ha : A.Fits 0) (ρ : Assignment V)
    (grow : ∀ ⦃x y⦄, Edge A ρ x y → x < y)
    {a b c d : Nat} (e₁ : Edge A ρ a b) (e₂ : Edge A ρ c d) (h : b ≤ c) :
    ∃ δ : Nat, 0 < δ ∧ ∀ ⦃τ x y⦄, Edge A τ x y → y = x + δ := by
  obtain ⟨W,r,X,Y,hx,hy,p⟩ := presentation A ha e₁.pos
  obtain ⟨σ,u,ux,uy⟩ := (p _ _ _).mp e₁
  obtain ⟨τ,v,vx,vy⟩ := (p _ _ _).mp e₂
  have ac : a < c := Nat.lt_of_lt_of_le (grow e₁) h
  rcases linear X hx with e | ⟨z,e⟩
  · rw [e] at ux vx
    omega
  rw [e] at ux vx
  have hz : coord σ z < coord τ z := by omega
  let n := value Y + wt Y σ + 1
  let θ := change σ z n
  have eq : ∀ ⦃k⦄ (w : KVar V k), θ (r w) = ρ w := by
    intro k w
    cases k with
    | arr => exact u w
    | star =>
      have ne : r w ≠ z := by
        intro he
        rw [← he] at hz
        unfold coord at hz
        rw [u w,v w] at hz
        exact Nat.lt_irrefl _ hz
      simpa [θ,change,ne,coord] using u w
  have high : wt X θ < wt Y θ := grow ((p _ _ _).mpr ⟨θ,eq,rfl,rfl⟩)
  have hz' : coord θ z = n := by simp [coord,θ,change]
  rw [e,hz'] at high
  unfold n at high
  rcases linear Y hy with f | ⟨w,f⟩
  · rw [f θ] at high
    omega
  rw [f θ] at high
  have ew : w = z := by
    apply Classical.byContradiction
    intro ne
    have es : coord θ w = coord σ w := by simp [θ,coord,change,ne]; rfl
    rw [es,f] at high
    omega
  subst w
  rw [hz'] at high
  unfold n at high
  refine ⟨value Y - value X,by omega,?_⟩
  intro η x y edge
  obtain ⟨μ,_,rfl,rfl⟩ := (p _ _ _).mp edge
  rw [e,f]
  omega

end FomegaCollapse.Jump
