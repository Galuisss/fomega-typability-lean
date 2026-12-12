import FomegaCollapse.PositiveTypes
import FomegaCollapse.RankRules
import FomegaCollapse.Witness

/-! The closed witness is an endomorphism one order above its index. -/
namespace FomegaCollapse.Positive

variable {V : List Kind} {Γ : OCtx V} {r l : Nat}

theorem J_fits (V : List Kind) : (J V).Fits l := by simp [J, Con.Fits, Kind.order]
theorem C_fits (V : List Kind) : (C V).Fits l := by simp [C, J, Con.Fits, Kind.order]

private theorem fits_var (hr : r ≤ l) (v : KVar V (κ r)) :
    (Con.var v).Fits l := by simpa [Con.Fits] using hr

theorem L_fits (hr : r ≤ l) {a : Con V (κ r)} (ha : a.Fits l) : (L r a).Fits l := by
  induction r generalizing V with
  | zero => exact ha
  | succ r ih =>
    have hr' : r ≤ l := by omega
    have hv := fits_var hr' (KVar.top (V := V))
    exact ⟨by simpa using hr', ih hr' hv, ih hr' (a := .ap (a.ren KRen.wk) (.var .top))
      ⟨ha.ren _, hv⟩⟩

theorem square_fits (hr : r+1 ≤ l) {a : Con V (κ (r+1))} (ha : a.Fits l) :
    (square r a).Fits l := by
  have hh := ha.ren (KRen.wk (j := κ r))
  exact ⟨by change (κ (r+1)).order ≤ l; simpa using hr,
    hh, hh, fits_var (by omega : r ≤ l) .top⟩

theorem initial_fits (hr : r+1 ≤ l) (V : List Kind) : (initial r V).Fits l := by
  cases r with
  | zero => exact ⟨hr, J_fits _, Nat.zero_le _⟩
  | succ r =>
    have h : r+1 ≤ l := by omega
    exact ⟨by change (κ (r+2)).order ≤ l; simpa using hr, square_fits h (fits_var h .top)⟩

theorem sigma_fits (hr : r+1 ≤ l) (V : List Kind) : (sigma r V).Fits l :=
  ⟨by simpa using hr, L_fits hr (fits_var hr .top), C_fits _, J_fits _⟩

private theorem at_input {f : Tm} {h : Con V (κ (r+1))}
    (hf : Ranked l Γ f (L (r+1) h)) {p : Con V (κ r)} (hp : p.Fits l) :
    Ranked l Γ f (.arr (L r p) (L r (.ap h p))) := by
  rw [L_succ] at hf
  simpa only [body_open] using Ranked.inst p hf hp

/-- Quantification over the lower kind gives both calls of the same variable. -/
theorem twice (hr : r+1 ≤ l) {h : Con V (κ (r+1))} (hh : h.Fits l)
    {i : Nat} (e : Γ[i]? = some (L (r+1) h)) :
    Ranked l Γ (Tm.square (.var i)) (L (r+1) (square r h)) := by
  let p : Con (κ r :: V) (κ r) := .var .top
  let h' := h.ren (KRen.wk (j := κ r))
  let Δ := L r p :: OCtx.wk Γ (κ r)
  have h0 : r ≤ l := by omega
  have hp : p.Fits l := fits_var h0 .top
  have hh' : h'.Fits l := hh.ren _
  have hf : Ranked l Δ (.var (i+1)) (L (r+1) h') := by
    apply Ranked.var _ (L_fits hr hh')
    simp [Δ, OCtx.wk, List.getElem?_map, e, h']
  have hx : Ranked l Δ (.var 0) (L r p) := .var rfl (L_fits h0 hp)
  have h1 := Ranked.ap (at_input hf hp) hx
  have h2 := Ranked.ap (at_input hf (p := .ap h' p) ⟨hh', hp⟩) h1
  rw [L_succ]
  refine Ranked.gen (Ranked.lam ?_ (L_fits h0 hp)) (by simpa using h0)
  change Ranked l Δ _ (L r (.ap ((square r h).ren KRen.wk) p))
  erw [square_ren]
  exact .conv h2 (L_conv r (square_beta r h' p).symm)
    (L_fits h0 (a := .ap (square r h') p) ⟨square_fits hr hh',hp⟩)

theorem seed_typed (hr : r+1 ≤ l) (Γ : OCtx V) :
    Ranked l Γ (Tm.seed r) (L (r+1) (initial r V)) := by
  rw [L_succ]
  refine Ranked.gen ?_ (by simp; omega)
  cases r with
  | zero =>
    let a : Con (.star :: V) .star := .var .top
    have ha : a.Fits l := Nat.zero_le _
    have hs : (Con.ap (initial 0 (.star :: V)) a).Fits l := ⟨initial_fits hr _, ha⟩
    refine Ranked.lam ?_ ha
    exact .conv (.lam (.var rfl ha) (J_fits _)) (.symm (.beta _ _)) hs
  | succ r =>
    let p : Con (κ (r+1) :: V) (κ (r+1)) := .var .top
    have h0 : r+1 ≤ l := by omega
    have hp : p.Fits l := fits_var h0 .top
    refine Ranked.lam ?_ (L_fits h0 hp)
    erw [initial_ren]
    exact .conv (twice h0 hp (i := 0) rfl) (L_conv (r+1) (initial_beta r p)).symm
      (L_fits h0 (a := .ap (initial (r+1) _) p) ⟨initial_fits hr _, hp⟩)

/-- Each argument of the tail lowers the iterator index by one. -/
theorem tail_typed (hr : r+1 ≤ l) {f : Tm} {h : Con V (κ (r+1))}
    (hh : h.Fits l) (hf : Ranked l Γ f (L (r+1) h)) :
    ∃ B, Ranked l Γ (Tm.tail r f) B ∧ B.Fits l := by
  induction r generalizing f with
  | zero => exact ⟨_, hf, L_fits hr hh⟩
  | succ r ih =>
    have h0 : r+1 ≤ l := by omega
    have hs := initial_fits h0 V
    exact ih h0 (h := .ap h (initial r V)) ⟨hh,hs⟩
      (.ap (at_input hf hs) (seed_typed h0 Γ))

private theorem feed {z f : Tm} (hz : Ranked l Γ z (sigma r V))
    {h : Con V (κ (r+1))} (hh : h.Fits l) (hf : Ranked l Γ f (L (r+1) h)) :
    Ranked l Γ (.ap z f) (.arr (C V) (J V)) := by
  unfold sigma at hz
  have hx := Ranked.inst h hz hh
  rw [sigma_open] at hx
  exact .ap hx hf

private theorem combine {k a b c : Tm} {B : Con V .star}
    (hk : Ranked l Γ k (C V))
    (ha : Ranked l Γ a (.arr (C V) (J V)))
    (hb : Ranked l Γ b (.arr (C V) (J V)))
    (hc : Ranked l Γ c B) (hB : B.Fits l) :
    Ranked l Γ (.ap (.ap (.ap k a) b) c) (J V) := by
  have ht : (Con.arr (C V) (J V)).Fits l := ⟨C_fits _, J_fits _⟩
  let W (U : List Kind) := Con.arr (C U) (J U)
  have h1 : Ranked l Γ k (.all .star (.all .star
      (.arr (W _) (.arr (.var (.old .top)) (.arr (.var .top) (J _)))))) :=
    .inst _ hk ht
  have h2 : Ranked l Γ k (.all .star
      (.arr (W _) (.arr (W _) (.arr (.var .top) (J _))))) :=
    .inst _ h1 ht
  have h3 : Ranked l Γ k (.arr (W _) (.arr (W _) (.arr B (J _)))) := .inst B h2 hB
  exact .ap (.ap (.ap h3 ha) hb) hc

/-- The two calls of z can use different constructors under a shared binder. -/
theorem witness (r : Nat) :
    Ranked (r+1) ([] : OCtx []) (Tm.witness r) (.arr (sigma r []) (sigma r [])) := by
  let V := [κ (r+1)]
  let h : Con V (κ (r+1)) := .var .top
  let Δ : OCtx V := [C V, L (r+1) h, sigma r V]
  have hr : r+1 ≤ r+1 := Nat.le_refl _
  have hh : h.Fits (r+1) := fits_var hr _
  have ht := L_fits hr hh
  have hz : Ranked (r+1) Δ (.var 2) (sigma r V) := .var rfl (sigma_fits hr _)
  have hf : Ranked (r+1) Δ (.var 1) (L (r+1) h) := .var rfl ht
  have hk : Ranked (r+1) Δ (.var 0) (C V) := .var rfl (C_fits _)
  obtain ⟨B,hc,hB⟩ := tail_typed hr hh hf
  have ha := feed hz (initial_fits hr V) (seed_typed hr Δ)
  have hb := feed hz (square_fits hr hh) (twice hr hh (i := 1) (Γ := Δ) rfl)
  refine Ranked.lam ?_ (sigma_fits hr _)
  refine Ranked.gen ?_ (by simp)
  refine Ranked.lam (Ranked.lam ?_ (C_fits _)) ht
  simp only [OCtx.wk, List.map_cons, List.map_nil, sigma_ren]
  exact combine hk ha hb hc hB

theorem witness_exists (r : Nat) :
    ∃ σ : Con [] .star, Ranked (r+1) [] (Tm.witness r) (.arr σ σ) :=
  ⟨sigma r [],witness r⟩

theorem witness_endAt (r : Nat) : EndAt (r+1) (Tm.witness r) :=
  ⟨[],sigma r [],witness r⟩

end FomegaCollapse.Positive
