import FomegaCollapse.FirstNormTpl

/-! Normalizing order-one assignments preserves the term and the bound
on the height of every normal judgment type. -/
namespace FomegaCollapse

variable {V : World} {K : List Kind} {Γ : OCtx K} {Δ : Ctx V}
  {m : Tm} {a : Con K .star} {H : Nat}

namespace Target

structure ReadCtx (p : Names V K) (Γ : OCtx K) (Δ : Ctx V) : Prop where
  length : Δ.length = Γ.length
  get ⦃i : Nat⦄ ⦃a : Con K .star⦄ : Γ[i]? = some a →
    ∃ T, Δ[i]? = some T ∧ a.Conv (read p T)

variable {p : Names V K} {T : Ty V}

theorem ReadCtx.nil (p : Names V K) : ReadCtx p [] [] where
  length := rfl
  get := by simp

theorem ReadCtx.cons (h : ReadCtx p Γ Δ) (e : a.Conv (read p T)) :
    ReadCtx p (a :: Γ) (T :: Δ) where
  length := congrArg Nat.succ h.length
  get := by
    intro i b hb
    cases i with
    | zero =>
      have eq : a = b := by simpa using hb
      subst b
      exact ⟨T, rfl, e⟩
    | succ i => exact h.get hb

theorem ReadCtx.wk (h : ReadCtx p Γ Δ) (n : Nat) :
    ReadCtx (p.up n) (OCtx.wk Γ (arity n)) (Ctx.wk Δ n) where
  length := by simp [OCtx.wk, Ctx.wk, h.length]
  get := by
    intro i b hb
    simp only [OCtx.wk, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨C, hC, e⟩ := h.get hc
    refine ⟨C.ren Ren.wk, by simp [Ctx.wk, hC], ?_⟩
    rw [← read_ren p (p.up n) Ren.wk KRen.wk (by intros; rfl)]
    exact e.ren KRen.wk

theorem ReadCtx.mapped (p : Names V K) (Δ : Ctx V) :
    ReadCtx p (Δ.map (read p)) Δ where
  length := (List.length_map _).symm
  get := by
    intro i b hb
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨T,hT,rfl⟩ := hb
    exact ⟨T,hT,.refl _⟩

theorem read_bound (h : normalHeight a ≤ H) (e : a.Conv (read p T)) :
    T.ht ≤ H := by rwa [normalHeight_conv e, normalHeight_read] at h

end Target
open Target

theorem Measured.toBHasAt (h : Measured normalHeight 1 H Γ m a)
    (p : Names V K) (hf : p.Full) (hi : p.Faithful) (hg : ReadCtx p Γ Δ)
    {T : Ty V} (et : a.Conv (read p T)) : BHas H Δ m T := by
  induction h generalizing V with
  | var e _ hu =>
    obtain ⟨U, hU, eU⟩ := hg.get e
    have eq := read_unique hi (eU.symm.trans et)
    exact .var (eq ▸ hU) (read_bound hu et)
  | ap _ hx _ ih jh =>
    obtain ⟨U,eU⟩ := read_exists hf hx.ranked.fits
    exact .ap (ih p hf hi hg (T := .arr U T) (.arr eU et)) (jh p hf hi hg eU)
  | lam hb ha hu ih =>
    obtain ⟨U,eU⟩ := read_exists hf ha
    obtain ⟨R,eR⟩ := read_exists hf hb.ranked.fits
    have eq := read_unique hi (A := T) (B := .arr U R) (et.symm.trans (.arr eU eR))
    subst T
    exact .lam (ih p hf hi (hg.cons eU) eR) (read_bound hu et)
  | gen hb hj hu ih =>
    obtain ⟨n,rfl⟩ := kind_arity hj
    obtain ⟨U,eU⟩ := read_exists (hf.up n) hb.ranked.fits
    have eq := read_unique hi (A := T) (B := .all n U) (et.symm.trans (.all eU))
    subst T
    exact .gen (ih _ (hf.up n) (hi.up n) (hg.wk n) eU) (read_bound hu et)
  | inst b ht hb hu ih =>
    obtain ⟨n,rfl⟩ := kind_arity hb.order
    obtain ⟨U,eU⟩ := read_exists (hf.up n) ht.ranked.fits.2
    obtain ⟨t,htpl⟩ := TplView.exists_of_fits hf hb
    have e := (eU.sub (KSub.first b)).trans (htpl.openAt U)
    have eq := read_unique hi (et.symm.trans e)
    subst T
    exact .inst t (ih p hf hi hg (T := .all n U) (.all eU)) (read_bound hu et)
  | conv _ e _ _ ih => exact ih p hf hi hg (e.trans et)

theorem Measured.toBHas (h : Measured normalHeight 1 H Γ m a)
    (p : Names V K) (hf : p.Full) (hi : p.Faithful) (hg : ReadCtx p Γ Δ) :
    ∃ T, BHas H Δ m T ∧ a.Conv (read p T) := by
  obtain ⟨T,e⟩ := read_exists hf h.ranked.fits
  exact ⟨T,h.toBHasAt p hf hi hg e,e⟩

theorem Ranked.toHas (h : Ranked 1 Γ m a)
    (p : Names V K) (hf : p.Full) (hi : p.Faithful) (hg : ReadCtx p Γ Δ) :
    ∃ T, Has Δ m T ∧ a.Conv (read p T) := by
  obtain ⟨_,hb⟩ := h.measured normalHeight
  obtain ⟨T,ht,e⟩ := hb.toBHas p hf hi hg
  exact ⟨T,ht.has,e⟩

namespace Target

theorem ReadCtx.of_fits {p : Names V K} (hf : p.Full)
    (hg : ∀ a ∈ Γ, Con.Fits 1 a) : ∃ Δ, ReadCtx p Γ Δ := by
  induction Γ with
  | nil => exact ⟨[], .nil p⟩
  | cons a Γ ih =>
    obtain ⟨T,e⟩ := read_exists hf (hg a (List.mem_cons_self ..))
    obtain ⟨Δ,hΔ⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    exact ⟨T :: Δ, hΔ.cons e⟩

/-- For a bijective naming, a given normal judgment corresponds exactly to
its reading in the explicit calculus, with the very same height bound. -/
theorem measured_read_iff (p : Names V K) (hf : p.Full) (hi : p.Faithful) (T : Ty V) :
    Measured normalHeight 1 H (Δ.map (read p)) m (read p T) ↔ BHas H Δ m T :=
  ⟨fun h => h.toBHasAt p hf hi (.mapped p Δ) (.refl _), fun h => h.measured p⟩

theorem ranked_read_iff (p : Names V K) (hf : p.Full) (hi : p.Faithful) (T : Ty V) :
    Ranked 1 (Δ.map (read p)) m (read p T) ↔ Has Δ m T := by
  refine ⟨?_, fun h => h.toRanked p⟩
  intro h
  obtain ⟨_,hb⟩ := h.measured normalHeight
  exact ((measured_read_iff p hf hi T).mp hb).has

theorem emptyNames_full : emptyNames.Full := by
  intro n x
  cases x

theorem emptyNames_faithful : emptyNames.Faithful := by
  intro n x
  cases x

theorem singletonNames_full : singletonNames.Full := by
  intro n x
  cases n with
  | zero =>
    change KVar [.star] .star at x
    cases x with
    | top => exact ⟨.b,rfl⟩
    | old y => cases y
  | succ n =>
    change KVar [.star] (.arr .star (arity n)) at x
    cases x with
    | old y => cases y

theorem singletonNames_faithful : singletonNames.Faithful := by
  intro n x y _
  cases x
  cases y
  rfl

end Target
end FomegaCollapse
