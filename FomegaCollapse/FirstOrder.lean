import FomegaCollapse.Curry
import FomegaCollapse.Substitution
import FomegaCollapse.Witness

namespace FomegaCollapse
variable {V W Z : World} {k n : Nat}
variable {Γ Δ : Ctx V} {t : Tm} {A B : Ty V}

theorem Ctx.sub_wk (s : Sub V W) (Γ : Ctx V) (k : Nat) :
    (Ctx.wk Γ k).map (Ty.sub (Sub.lift s k)) = Ctx.wk (Γ.map (Ty.sub s)) k := by
  simp only [Ctx.wk, List.map_map, Function.comp_def, Ty.sub_wk]

theorem Ty.open_wk (A : Ty V) (t : Tpl V k) :
    (A.ren Ren.wk).sub (Sub.openAt t) = A := by
  have h := Ty.ren_sub Sub.identity (Sub.openAt t) Ren.wk (fun ⦃_⦄ x => x)
    (by intro n x; exact Tpl.atom_ren _ _) A
  simpa only [Ty.sub_id, Ty.ren_id] using h.symm

theorem Ctx.open_wk (Γ : Ctx V) (t : Tpl V k) :
    (Ctx.wk Γ k).map (Ty.sub (Sub.openAt t)) = Γ := by
  simp only [Ctx.wk, List.map_map, Function.comp_def, Ty.open_wk]
  exact List.map_id _

theorem Has.sub (ht : Has Γ t A) (s : Sub V W) :
    Has (Γ.map (Ty.sub s)) t (A.sub s) := by
  induction ht generalizing W with
  | var h => exact .var (by simp [List.getElem?_map, h])
  | ap hf hx ih jh => exact .ap (ih s) (jh s)
  | lam h ih => exact .lam (ih s)
  | gen h ih =>
    simp only [Ty.sub]
    apply Has.gen
    simpa only [Ctx.sub_wk] using ih (Sub.lift s _)
  | inst C h ih =>
    rw [Ty.sub_open]
    apply Has.inst
    exact ih s

theorem Has.ren (ht : Has Γ t A) (r : Ren V W) :
    Has (Γ.map (Ty.ren r)) t (A.ren r) := by
  let s : Sub V W := fun ⦃_⦄ x => Tpl.atom (r x)
  have he (a : Ty V) : a.ren r = a.sub s := by
    have e := Ty.ren_sub Sub.identity s (fun ⦃_⦄ x => x) r
      (by intro i x; exact Tpl.atom_ren _ _) a
    simpa only [Ty.sub_id, Ty.ren_id] using e
  simpa only [funext he] using ht.sub s

theorem Has.wk (ht : Has Γ t A) (k : Nat) :
    Has (Ctx.wk Γ k) t (A.ren Ren.wk) := ht.ren Ren.wk

theorem Has.rename (ht : Has Γ t A) (r : Nat → Nat)
    (hr : ∀ i T, Γ[i]? = some T → Δ[r i]? = some T) :
    Has Δ (t.ren r) A := by
  induction ht generalizing r with
  | var h => exact Has.var (hr _ _ h)
  | ap hf hx ih jh => exact .ap (ih r hr) (jh r hr)
  | lam h ih =>
    apply Has.lam
    apply ih (Tm.up r)
    intro i T hi
    cases i with
    | zero => exact hi
    | succ i => exact hr i T hi
  | gen h ih =>
    apply Has.gen
    apply ih r
    intro i T hi
    simp only [Ctx.wk, List.getElem?_map, Option.map_eq_some_iff] at *
    obtain ⟨U, hu, rfl⟩ := hi
    exact ⟨U, hr _ _ hu, rfl⟩
  | inst C h ih => exact .inst C (ih r hr)

theorem Has.cut (ht : Has Γ t A) (s : Nat → Tm)
    (hs : ∀ i T, Γ[i]? = some T → Has Δ (s i) T) :
    Has Δ (t.sub s) A := by
  induction ht generalizing s with
  | var h => exact hs _ _ h
  | ap hf hx ih jh => exact .ap (ih s hs) (jh s hs)
  | lam h ih =>
    apply Has.lam
    apply ih (Tm.lift s)
    intro i T hi
    cases i with
    | zero => exact Has.var hi
    | succ i =>
      exact (hs i T hi).rename Nat.succ (by intro j U e; exact e)
  | @gen V Γ t k A h ih =>
    apply Has.gen
    apply ih s
    intro i T hi
    simp only [Ctx.wk, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨U, hu, rfl⟩ := hi
    exact (hs _ _ hu).wk k
  | inst C h ih => exact .inst C (ih s hs)

theorem Has.beta (ht : Has (A::Γ) t B) {x : Tm} (hx : Has Γ x A) :
    Has Γ (t.sub (Tm.first x)) B := by
  apply ht.cut
  intro i T hi
  cases i with
  | zero =>
    have e : A = T := by simpa using hi
    exact e ▸ hx
  | succ i => exact Has.var hi

theorem Has.crop (ht : Has Γ t A) (h : t.Below n) : Has (Γ.take n) t A := by
  induction ht generalizing n with
  | @var _ _ i _ e =>
    have hi : i < n := h
    exact Has.var (by simp [hi, e])
  | ap _ _ ih jh =>
    rw [Tm.Below] at h
    exact .ap (ih h.1) (jh h.2)
  | lam _ ih => exact .lam (ih (n := n+1) h)
  | gen _ ih =>
    apply Has.gen
    simpa only [Ctx.wk, List.map_take] using ih h
  | inst C _ ih => exact Has.inst C (ih h)

end FomegaCollapse
