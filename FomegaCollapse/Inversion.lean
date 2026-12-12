import FomegaCollapse.FirstOrder

namespace FomegaCollapse
variable {V W Z : World} {k i : Nat}
variable {Γ : Ctx V} {t f x : Tm} {A B : Ty V}

/-- Inversion of a lambda, retaining all eigenvariables of its quantifier prefix. -/
def Body (t : Tm) : {V : World} → Ctx V → Ty V → Prop
  | _, _, .app .. => False
  | _, Γ, .arr A B => Has (A::Γ) t B
  | _, Γ, .all k A => Body t (Ctx.wk Γ k) A

theorem Body.sub (ht : Body t Γ A) (s : Sub V W) :
    Body t (Γ.map (Ty.sub s)) (A.sub s) := by
  induction A generalizing W with
  | app => contradiction
  | arr => exact Has.sub ht s
  | all k A ih =>
    simp only [Ty.sub, Body]
    rw [← Ctx.sub_wk]
    exact ih ht (Sub.lift s k)

theorem Has.body (ht : Has Γ (.lam t) A) : Body t Γ A := by
  generalize he : Tm.lam t = u at ht
  induction ht with
  | var | ap => contradiction
  | lam h ih => cases he; exact h
  | gen h ih => exact ih he
  | inst C h ih =>
    have hh := ih he
    rw [Body] at hh
    have aux := hh.sub (Sub.openAt C)
    rwa [Ctx.open_wk] at aux

theorem Has.inv_lam (ht : Has Γ (.lam t) (.arr A B)) : Has (A::Γ) t B :=
  ht.body

def Tpl.dummy (V : World) (k : Nat) : Tpl V k :=
  .all 0 (.app .top Fin.elim0)

theorem Has.inv_ap (ht : Has Γ (.ap f x) A) :
    ∃ U D, Has Γ f (.arr U D) ∧ Has Γ x U := by
  generalize he : Tm.ap f x = u at ht
  induction ht with
  | var | lam => contradiction
  | ap hf hx _ _ => cases he; exact ⟨_, _, hf, hx⟩
  | inst C h ih => exact ih he
  | @gen V Γ t k A h ih =>
    obtain ⟨U,D,hf,hx⟩ := ih he
    let s := Sub.openAt (Tpl.dummy V k)
    have f' := hf.sub s
    have x' := hx.sub s
    simp only [s, Ctx.open_wk, Ty.sub] at f' x'
    exact ⟨_, _, f', x'⟩

/-- After removing an outer quantifier prefix, the domain is an instance
of the fixed open type T. Only globally bounded substitutions are needed. -/
def Root (T : Ty W) : {V : World} → Ty V → Prop
  | _, .app .. => False
  | V, .arr P _ => ∃ s : Sub W V, Sub.Finite s ∧ P = T.sub s
  | _, .all _ A => Root T A

theorem Root.sub {T : Ty W} (h : Root T A) (s : Sub V Z) (hs : Sub.Finite s) :
    Root T (A.sub s) := by
  induction A generalizing Z with
  | app => contradiction
  | arr P Q =>
    obtain ⟨g,hg,rfl⟩ := h
    exact ⟨Sub.comp g s, hg.comp hs, Ty.sub_sub ..⟩
  | all k A ih =>
    obtain ⟨b,hb⟩ := hs
    exact ih h (Sub.lift s k) ⟨b,hb.lift k⟩

theorem Root.ren {T : Ty W} (h : Root T A) (r : Ren V Z) : Root T (A.ren r) := by
  let s : Sub V Z := fun ⦃_⦄ x => Tpl.atom (r x)
  have e := Ty.ren_sub Sub.identity s (fun ⦃_⦄ x => x) r
    (by intro i x; exact Tpl.atom_ren _ _) A
  rw [Ty.sub_id, Ty.ren_id] at e
  rw [e]
  exact h.sub s ⟨2,Nat.le_refl _,fun ⦃_⦄ _ => Tpl.ht_atom _⟩

theorem Body.opening (ht : Body t Γ A) :
    ∃ (Z : World) (r : Ren V Z) (P Q : Ty Z),
      Root P A ∧ Has (P::Γ.map (Ty.ren r)) t Q := by
  induction A with
  | app => contradiction
  | @arr V P Q =>
    refine ⟨V, (fun ⦃_⦄ x => x), P, Q,
      ⟨Sub.identity, ⟨2, Nat.le_refl _, fun ⦃_⦄ _ => Tpl.ht_atom _⟩, P.sub_id.symm⟩, ?_⟩
    have e : ∀ Γ : Ctx V, Γ.map (Ty.ren (fun ⦃_⦄ x => x)) = Γ := by
      intro Δ
      induction Δ <;> simp_all [Ty.ren_id]
    rw [e]
    exact ht
  | all k A ih =>
    rw [Body] at ht
    obtain ⟨Z, r, P, Q, root, h⟩ := ih ht
    refine ⟨Z, (fun ⦃_⦄ x => r (.old x)), P,Q,root,?_⟩
    simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk] using h

theorem Has.var_root {T : Ty W} (ht : Has Γ (.var i) A)
    (u : Ty V) (hu : Γ[i]? = some u) (root : Root T u) : Root T A := by
  generalize he : Tm.var i = v at ht
  induction ht with
  | ap | lam => contradiction
  | var h =>
    cases he
    rw [hu] at h
    cases h
    exact root
  | @gen V Γ t k A h ih =>
    exact ih _ (by simp [Ctx.wk, hu]) (root.ren Ren.wk) he
  | inst C h ih =>
    have hh := ih u hu root he
    rw [Root] at hh
    exact hh.sub (Sub.openAt C) (Sub.finite_open C)

end FomegaCollapse
