import FomegaCollapse.RankRules
import FomegaCollapse.Witness

namespace FomegaCollapse

variable {V : List Kind} {Γ Δ : OCtx V} {t u : Tm} {A B : Con V .star} {r : Nat}

theorem OCtx.open_wk (Γ : OCtx V) {k} (b : Con V k) :
    (OCtx.wk Γ k).map (Con.sub (KSub.first b)) = Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    change (a.ren KRen.wk).openAt b :: (OCtx.wk Γ k).map (Con.sub (KSub.first b)) = _
    rw [Con.open_wk, ih]

def Con.dummy (V : List Kind) : (k : Kind) → Con V k
  | .star => .all .star (.var .top)
  | .arr j k => .lam (Con.dummy (j :: V) k)

theorem Con.dummy_fits (V : List Kind) {k : Kind} (h : k.order ≤ r) :
    (Con.dummy V k).Fits r := by
  induction k generalizing V with
  | star => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | arr i j _ ih =>
    refine ⟨h,ih _ ?_⟩
    simp only [Kind.order] at h
    omega

namespace Ranked

theorem rename (ht : Ranked r Γ t A) (ρ : Nat → Nat)
    (hρ : ∀ i T, Γ[i]? = some T → Δ[ρ i]? = some T) :
    Ranked r Δ (t.ren ρ) A := by
  induction ht generalizing ρ with
  | var e ha => exact .var (hρ _ _ e) ha
  | ap _ _ ih jh => exact .ap (ih ρ hρ) (jh ρ hρ)
  | lam _ ha ih =>
    refine .lam (ih (Tm.up ρ) ?_) ha
    intro i T hi
    cases i with
    | zero => exact hi
    | succ i => exact hρ i T hi
  | gen _ hi ih =>
    apply Ranked.gen _ hi
    apply ih ρ
    intro i T h
    simp only [OCtx.wk, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
    obtain ⟨U,hU,rfl⟩ := h
    exact ⟨_, hρ i U hU, rfl⟩
  | inst b _ hb ih => exact .inst b (ih ρ hρ) hb
  | conv _ e ha ih => exact .conv (ih ρ hρ) e ha

/-- Strengthening along an injective change of term names. -/
theorem unrename (ρ : Nat → Nat) (ht : Ranked r Γ (t.ren ρ) A)
    (hρ : ∀ i T, Γ[ρ i]? = some T → Δ[i]? = some T) :
    Ranked r Δ t A := by
  generalize e : t.ren ρ = v at ht
  induction ht generalizing ρ t with
  | var h ha =>
    cases t <;> cases e
    exact .var (hρ _ _ h) ha
  | ap _ _ ih jh =>
    cases t <;> cases e
    exact .ap (ih ρ hρ rfl) (jh ρ hρ rfl)
  | lam _ ha ih =>
    cases t <;> cases e
    refine .lam (ih (Tm.up ρ) ?_ rfl) ha
    intro i T hi
    cases i with
    | zero => exact hi
    | succ i => exact hρ i T hi
  | gen _ hj ih =>
    apply Ranked.gen _ hj
    refine ih ρ ?_ e
    intro i T h
    simp only [OCtx.wk, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
    obtain ⟨U,hU,rfl⟩ := h
    exact ⟨_,hρ i U hU,rfl⟩
  | inst b _ hb ih => exact .inst b (ih ρ hρ e) hb
  | conv _ d ha ih => exact .conv (ih ρ hρ e) d ha

theorem cut (ht : Ranked r Γ t A) (s : Nat → Tm)
    (hs : ∀ i T, Γ[i]? = some T → T.Fits r → Ranked r Δ (s i) T) :
    Ranked r Δ (t.sub s) A := by
  induction ht generalizing s with
  | var h ha => exact hs _ _ h ha
  | ap _ _ ih jh => exact .ap (ih s hs) (jh s hs)
  | lam _ ha ih =>
    refine .lam (ih (Tm.lift s) ?_) ha
    intro i T h hT
    cases i with
    | zero => exact .var h hT
    | succ i => exact (hs i T h hT).rename Nat.succ (by intros; assumption)
  | @gen V Γ t k a _ hj ih =>
    apply Ranked.gen _ hj
    apply ih s
    intro i T h hT
    simp only [OCtx.wk, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨U,hU,rfl⟩ := h
    have hu : U.Fits r := by
      have hx := hT.sub (KSub.Fits.first (Con.dummy_fits V hj))
      change ((U.ren KRen.wk).openAt (Con.dummy V k)).Fits r at hx
      rwa [Con.open_wk] at hx
    exact (hs i U hU hu).wk _
  | inst b _ hb ih => exact .inst b (ih s hs) hb
  | conv _ e ha ih => exact .conv (ih s hs) e ha

theorem beta (ht : Ranked r (A::Γ) t B) (hx : Ranked r Γ u A) :
    Ranked r Γ (t.sub (Tm.first u)) B := by
  apply ht.cut
  intro i T hi hT
  cases i with
  | zero =>
    have e : A = T := by simpa using hi
    exact e ▸ hx
  | succ i => exact .var hi hT

theorem changeDomain (ht : Ranked r (A::Γ) t B) {A' : Con V .star}
    (h : A'.Conv A) (ha : A'.Fits r) : Ranked r (A'::Γ) t B := by
  rw [← Tm.sub_id t]
  apply ht.cut
  intro i T hi hT
  cases i with
  | zero =>
    have e : A = T := by simpa using hi
    subst T
    exact .conv (.var rfl ha) h hT
  | succ i => exact .var hi hT

end Ranked
end FomegaCollapse
