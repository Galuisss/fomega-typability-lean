import FomegaCollapse.Rank

namespace FomegaCollapse

variable {V W Z : List Kind} {i j k : Kind} {r n : Nat}
variable {a : Con V k} {s : KSub V W}

theorem Con.Fits.order (h : a.Fits r) : k.order ≤ r := by
  induction a with
  | var => exact h
  | ap _ _ ih _ =>
    have e := ih h.1
    simp only [Kind.order] at e
    omega
  | lam => exact h.1
  | arr | all => exact Nat.zero_le _

theorem Con.Fits.ren (h : a.Fits r) (ρ : KRen V W) : (a.ren ρ).Fits r := by
  induction a generalizing W with
  | var => exact h
  | ap _ _ ih jh | arr _ _ ih jh => exact ⟨ih h.1 ρ,jh h.2 ρ⟩
  | lam _ ih | all _ _ ih => exact ⟨h.1,ih h.2 (ρ.lift _)⟩

theorem KSub.Fits.lift (h : KSub.Fits r s) (j : Kind) : KSub.Fits r (s.lift j) := by
  intro i x hi
  cases x with
  | top => exact hi
  | old y => exact (h y hi).ren KRen.wk

theorem KSub.Fits.first (h : a.Fits r) : KSub.Fits r (KSub.first a) := by
  intro i x hi
  cases x with
  | top => exact h
  | old => exact hi

theorem Con.Fits.sub (h : a.Fits r) (hs : KSub.Fits r s) : (a.sub s).Fits r := by
  induction a generalizing W with
  | var x => exact hs x h
  | ap _ _ ih jh | arr _ _ ih jh => exact ⟨ih h.1 hs,jh h.2 hs⟩
  | lam _ ih | all _ _ ih => exact ⟨h.1,ih h.2 (hs.lift _)⟩

theorem Con.Fits.mono (h : a.Fits r) (le : r ≤ n) : a.Fits n := by
  induction a with
  | var => exact Nat.le_trans h le
  | ap _ _ ih jh | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | lam _ ih | all _ _ ih => exact ⟨Nat.le_trans h.1 le,ih h.2⟩

theorem KSub.Fits.comp {t : KSub W Z} (hs : KSub.Fits r s) (ht : KSub.Fits r t) :
    KSub.Fits r (V := V) (W := Z) (fun ⦃_⦄ x => (s x).sub t) :=
  fun ⦃_⦄ x h => (hs x h).sub ht

variable {Γ : OCtx V} {m : Tm} {A : Con V .star}

namespace Ranked

theorem fits (h : Ranked r Γ m A) : A.Fits r := by
  induction h with
  | var _ ha | conv _ _ ha => exact ha
  | ap _ _ ih => exact ih.2
  | lam _ ha ih | gen _ ha ih => exact ⟨ha, ih⟩
  | inst _ _ hb ih => exact Con.Fits.sub ih.2 (KSub.Fits.first hb)

theorem omega (h : Ranked r Γ m A) : Omega Γ m A := by
  induction h with
  | var e _ => exact .var e
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ _ ih => exact .lam ih
  | gen _ _ ih => exact .gen ih
  | inst b _ _ ih => exact .inst b ih
  | conv _ e _ ih => exact .conv ih e

theorem mono (h : Ranked r Γ m A) (le : r ≤ n) : Ranked n Γ m A := by
  induction h with
  | var e ha => exact .var e (ha.mono le)
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ha ih => exact .lam ih (ha.mono le)
  | gen _ hj ih => exact .gen ih (Nat.le_trans hj le)
  | inst b _ hb ih => exact .inst b ih (hb.mono le)
  | conv _ e ha ih => exact .conv ih e (ha.mono le)

theorem sub (h : Ranked r Γ m A) (s : KSub V W) (hs : KSub.Fits r s) :
    Ranked r (Γ.map (Con.sub s)) m (A.sub s) := by
  induction h generalizing W with
  | var e ha => exact .var (by simp [List.getElem?_map, e]) (ha.sub hs)
  | ap _ _ ih jh => exact .ap (ih s hs) (jh s hs)
  | lam _ ha ih => exact .lam (ih s hs) (ha.sub hs)
  | gen _ hj ih =>
    apply Ranked.gen _ hj
    simpa only [OCtx.sub_wk] using ih _ (hs.lift _)
  | inst b _ hb ih =>
    rw [Con.sub_open]
    exact .inst (b.sub s) (ih s hs) (hb.sub hs)
  | conv _ e ha ih => exact .conv (ih s hs) (e.sub s) (ha.sub hs)

theorem ren (h : Ranked r Γ m A) (ρ : KRen V W) :
    Ranked r (Γ.map (Con.ren ρ)) m (A.ren ρ) := by
  have eq : @Con.ren V W .star ρ = Con.sub ρ.toSub := by
    funext B
    exact B.ren_eq_sub ρ
  rw [eq]
  exact h.sub ρ.toSub (fun ⦃_⦄ _ h => h)

theorem wk (h : Ranked r Γ m A) (j : Kind) :
    Ranked r (OCtx.wk Γ j) m (A.ren KRen.wk) := h.ren KRen.wk

end Ranked
end FomegaCollapse
