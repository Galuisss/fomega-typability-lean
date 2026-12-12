import FomegaCollapse.Inversion

namespace FomegaCollapse

/-- First-order assignment with a bound on the height of every judgment type.
The application conclusion is a subtree of the operator type. -/
inductive BHas (h : Nat) : {V : World} → Ctx V → Tm → Ty V → Prop where
  | var {V : World} {Γ : Ctx V} {i A} (hx : Γ[i]? = some A) (ha : A.ht ≤ h) :
      BHas h Γ (.var i) A
  | ap {V : World} {Γ : Ctx V} {f x A B} :
      BHas h Γ f (.arr A B) → BHas h Γ x A → BHas h Γ (.ap f x) B
  | lam {V : World} {Γ : Ctx V} {t A B} :
      BHas h (A::Γ) t B → (Ty.arr A B).ht ≤ h → BHas h Γ (.lam t) (.arr A B)
  | gen {V : World} {Γ : Ctx V} {t} {k : Nat} {A : Ty (Next V k)} :
      BHas h (Ctx.wk Γ k) t A → (Ty.all k A).ht ≤ h → BHas h Γ t (.all k A)
  | inst {V : World} {Γ : Ctx V} {t} {k : Nat} {A : Ty (Next V k)} (C : Tpl V k) :
      BHas h Γ t (.all k A) → (A.sub (Sub.openAt C)).ht ≤ h →
      BHas h Γ t (A.sub (Sub.openAt C))

namespace BHas
variable {V W : World} {Γ : Ctx V} {t : Tm} {A : Ty V} {h b : Nat}

theorem has (ht : BHas h Γ t A) : Has Γ t A := by
  induction ht with
  | var hx => exact .var hx
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ _ ih => exact .lam ih
  | gen _ _ ih => exact .gen ih
  | inst C _ _ ih => exact .inst C ih

theorem ht (ht : BHas h Γ t A) : A.ht ≤ h := by
  induction ht with
  | ap _ _ ih =>
    simp only [Ty.ht] at ih
    omega
  | _ => assumption

theorem mono (ht : BHas h Γ t A) (hb : h ≤ b) : BHas b Γ t A := by
  induction ht with
  | var hx ha => exact .var hx (Nat.le_trans ha hb)
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ha ih => exact .lam ih (Nat.le_trans ha hb)
  | gen _ ha ih => exact .gen ih (Nat.le_trans ha hb)
  | inst C _ ha ih => exact .inst C ih (Nat.le_trans ha hb)

theorem sub (ht : BHas h Γ t A) (s : Sub V W) (hs : Sub.Bd s b) :
    BHas (h*b) (Γ.map (Ty.sub s)) t (A.sub s) := by
  induction ht generalizing W with
  | var hx ha =>
    exact .var (by simp [List.getElem?_map, hx])
      (Nat.le_trans (Ty.ht_sub hs _) (Nat.mul_le_mul_right b ha))
  | ap _ _ ih jh => exact .ap (ih s hs) (jh s hs)
  | @lam _ _ _ A B _ ha ih =>
    exact .lam (ih s hs) (Nat.le_trans (Ty.ht_sub hs (.arr A B)) (Nat.mul_le_mul_right b ha))
  | @gen _ _ _ k A _ ha ih =>
    apply BHas.gen
    · simpa only [Ctx.sub_wk] using ih (Sub.lift s k) (hs.lift k)
    · exact Nat.le_trans (Ty.ht_sub hs (.all k A)) (Nat.mul_le_mul_right b ha)
  | @inst _ _ _ _ A C _ ha ih =>
    have he := Nat.le_trans (Ty.ht_sub hs (A.sub (Sub.openAt C))) (Nat.mul_le_mul_right b ha)
    rw [Ty.sub_open] at he ⊢
    exact .inst _ (ih s hs) he

theorem ren (ht : BHas h Γ t A) (r : Ren V W) :
    BHas h (Γ.map (Ty.ren r)) t (A.ren r) := by
  induction ht generalizing W with
  | var hx ha =>
    exact .var (by simp [List.getElem?_map, hx]) (by simpa only [Ty.ht_ren] using ha)
  | ap _ _ ih jh => exact .ap (ih r) (jh r)
  | lam _ ha ih =>
    exact .lam (ih r) (by simpa only [Ty.ht, Ty.ht_ren] using ha)
  | gen _ ha ih =>
    apply BHas.gen
    · simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk, Ren.lift]
        using ih (Ren.lift r _)
    · simpa only [Ty.ht, Ty.ht_ren] using ha
  | @inst _ _ _ k A C _ ha ih =>
    have he : (A.sub (Sub.openAt C)).ren r =
        (A.ren (Ren.lift r k)).sub (Sub.openAt (C.ren (Ren.slots r k))) := by
      apply Ty.ren_sub
      intro i x
      cases x with
      | top => rfl
      | old x => exact Tpl.atom_ren r x
    rw [he]
    apply BHas.inst _ (ih r)
    rwa [← he, Ty.ht_ren]

end BHas
end FomegaCollapse

namespace FomegaCollapse

theorem Has.bounded {V : World} {Γ : Ctx V} {t : Tm} {A : Ty V}
    (h : Has Γ t A) : ∃ H, BHas H Γ t A := by
  induction h with
  | var hx => exact ⟨_,.var hx (Nat.le_refl _)⟩
  | ap _ _ ih jh =>
    obtain ⟨j,hf⟩ := ih
    obtain ⟨k,hx⟩ := jh
    exact ⟨max j k,.ap (hf.mono (Nat.le_max_left ..)) (hx.mono (Nat.le_max_right ..))⟩
  | lam _ ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.lam (ht.mono (Nat.le_max_left ..)) (Nat.le_max_right ..)⟩
  | gen _ ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.gen (ht.mono (Nat.le_max_left ..)) (Nat.le_max_right ..)⟩
  | inst C _ ih =>
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,.inst C (ht.mono (Nat.le_max_left ..)) (Nat.le_max_right ..)⟩

end FomegaCollapse
