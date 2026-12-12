import FomegaCollapse.Bounded
import FomegaCollapse.LowerTrim

/-! Quantitative generation. Store the body at the abstraction rule and compose
all later type substitutions. Only the final instance is trimmed and replayed. -/
namespace FomegaCollapse

variable {V W : World} {Γ : Ctx V} {m f x : Tm} {A B T : Ty V} {H K : Nat}

private theorem ctx_ren_id (Γ : Ctx V) :
    Γ.map (Ty.ren (fun ⦃_⦄ x => x)) = Γ := by
  induction Γ <;> simp_all [Ty.ren_id]

private theorem ctx_sub_id (Γ : Ctx V) :
    Γ.map (Ty.sub Sub.identity) = Γ := by
  induction Γ <;> simp_all

def BOrigin (H : Nat) : {V : World} → Ctx V → Tm → Ty V → Prop
  | _, _, _, .app .. => False
  | V, Γ, m, .arr A B =>
      ∃ (W : World) (s : Sub W V) (Δ : Ctx W) (P Q : Ty W),
        BHas H (P :: Δ) m Q ∧ Δ.map (Ty.sub s) = Γ ∧ P.sub s = A ∧ Q.sub s = B
  | _, Γ, m, .all k A => BOrigin H (Ctx.wk Γ k) m A

theorem BOrigin.sub (h : BOrigin H Γ m T) (s : Sub V W) :
    BOrigin H (Γ.map (Ty.sub s)) m (T.sub s) := by
  induction T generalizing W with
  | app => contradiction
  | arr =>
    obtain ⟨Z, g, Δ, P, Q, hb, rfl, rfl, rfl⟩ := h
    refine ⟨Z, Sub.comp g s, Δ, P, Q, hb, ?_, (Ty.sub_sub ..).symm, (Ty.sub_sub ..).symm⟩
    simp only [List.map_map, Function.comp_def, Ty.sub_sub]
  | all k A ih =>
    simp only [Ty.sub, BOrigin, ← Ctx.sub_wk]
    exact ih h (Sub.lift s k)

theorem BHas.origin (h : BHas H Γ (.lam m) T) : BOrigin H Γ m T := by
  generalize he : Tm.lam m = t at h
  induction h with
  | var | ap => contradiction
  | @lam V Γ t P Q hb _ _ =>
    cases he
    refine ⟨V, Sub.identity, Γ, P, Q, hb, ?_, Ty.sub_id _, Ty.sub_id _⟩
    exact ctx_sub_id Γ
  | gen _ _ ih => exact ih he
  | inst C _ _ ih =>
    have ho := ih he
    rw [BOrigin] at ho
    have h' := ho.sub (Sub.openAt C)
    rwa [Ctx.open_wk] at h'

private theorem map_trim (Δ : Ctx W) (s : Sub W V)
    (h : ∀ T ∈ Δ.map (Ty.sub s), T.ht ≤ K) :
    Δ.map (Ty.sub (Sub.trim s K)) = Δ.map (Ty.sub s) := by
  apply List.map_congr_left
  intro A ha
  exact Ty.sub_trim A (h _ (List.mem_map_of_mem ha))

theorem BOrigin.inv_lam (h : BOrigin H Γ m (.arr A B)) (hh : 2 ≤ K)
    (hg : ∀ T ∈ Γ, T.ht ≤ K) (ha : A.ht ≤ K) (hb : B.ht ≤ K) :
    BHas (H*K) (A :: Γ) m B := by
  obtain ⟨W, s, Δ, P, Q, ht, rfl, rfl, rfl⟩ := h
  have h' := ht.sub _ (Sub.trim_bd s hh)
  rwa [List.map_cons, Ty.sub_trim P ha, map_trim Δ s hg, Ty.sub_trim Q hb] at h'

theorem BHas.inv_lam (h : BHas H Γ (.lam m) (.arr A B)) (hh : 2 ≤ H)
    (hg : ∀ T ∈ Γ, T.ht ≤ H) : BHas (H*H) (A :: Γ) m B := by
  have ht := h.ht
  rw [Ty.ht] at ht
  exact h.origin.inv_lam hh hg (by omega) (by omega)

theorem BOrigin.open_lam (h : BOrigin H Γ m T) (hh : 2 ≤ K)
    (hg : ∀ A ∈ Γ, A.ht ≤ K) (ht : T.ht ≤ K) :
    ∃ (W : World) (r : Ren V W) (P Q : Ty W),
      Root P T ∧ BHas (H*K) (P :: Γ.map (Ty.ren r)) m Q := by
  induction T with
  | app => contradiction
  | @arr V P Q =>
    rw [Ty.ht] at ht
    refine ⟨V, (fun ⦃_⦄ x => x), P, Q,
      ⟨Sub.identity, ⟨2, Nat.le_refl _, fun ⦃_⦄ _ => Tpl.ht_atom _⟩, P.sub_id.symm⟩, ?_⟩
    rw [ctx_ren_id]
    exact h.inv_lam hh hg (by omega) (by omega)
  | all k A ih =>
    rw [BOrigin] at h
    rw [Ty.ht] at ht
    have hw : ∀ U ∈ Ctx.wk Γ k, U.ht ≤ K := by
      intro U hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      rw [Ty.ht_ren]
      exact hg a ha
    obtain ⟨W, r, P, Q, root, hb⟩ := ih h hw (by omega)
    refine ⟨W, fun ⦃_⦄ x => r (.old x), P, Q, root, ?_⟩
    simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk] using hb

theorem BHas.open_lam (h : BHas H Γ (.lam m) T) (hh : 2 ≤ H)
    (hg : ∀ A ∈ Γ, A.ht ≤ H) :
    ∃ (W : World) (r : Ren V W) (P Q : Ty W),
      Root P T ∧ BHas (H*H) (P :: Γ.map (Ty.ren r)) m Q :=
  h.origin.open_lam hh hg h.ht

theorem BHas.open_ap (h : BHas H Γ (.ap f x) T) :
    ∃ (W : World) (r : Ren V W) (P Q : Ty W),
      BHas H (Γ.map (Ty.ren r)) f (.arr P Q) ∧ BHas H (Γ.map (Ty.ren r)) x P ∧
      (∀ {U : World} {R : Ty U}, Root R Q → Root R T) := by
  generalize he : Tm.ap f x = t at h
  induction h with
  | var | lam => contradiction
  | @ap V Γ _ _ P Q hf hx _ _ =>
    cases he
    refine ⟨V, (fun ⦃_⦄ x => x), P, Q, ?_, ?_, fun r => r⟩
    · rwa [ctx_ren_id]
    · rwa [ctx_ren_id]
  | gen _ _ ih =>
    obtain ⟨W, r, P, Q, hf, hx, e⟩ := ih he
    refine ⟨W, fun ⦃_⦄ x => r (.old x), P, Q, ?_, ?_, fun h => e h⟩
    · simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk] using hf
    · simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk] using hx
  | inst C _ _ ih =>
    obtain ⟨W, r, P, Q, hf, hx, e⟩ := ih he
    refine ⟨W, r, P, Q, hf, hx, ?_⟩
    intro U R h
    have hr := e h
    rw [Root] at hr
    exact hr.sub _ (Sub.finite_open C)

end FomegaCollapse
