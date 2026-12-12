import FomegaCollapse.Target
import FomegaCollapse.ChainHeight

/-! The projection-only variant of Mini. A variable cannot be used to
instantiate a quantifier. -/

namespace FomegaCollapse.Target

inductive Proj : {V : World} → Ctx V → Tm → Ty V → Prop where
  | var {V : World} {Γ : Ctx V} {i A} (h : Γ[i]? = some A) : Proj Γ (.var i) A
  | ap {V : World} {Γ : Ctx V} {f x A B} :
      Proj Γ f (.arr A B) → Proj Γ x A → Proj Γ (.ap f x) B
  | lam {V : World} {Γ : Ctx V} {t A B} :
      Binary A → Proj (A::Γ) t B → Proj Γ (.lam t) (.arr A B)
  | gen {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} :
      Proj (Ctx.wk Γ 2) t A → Proj Γ t (.all 2 A)
  | inst {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} (b : Bool) :
      Proj Γ t (.all 2 A) → Proj Γ t (A.sub (Sub.openAt (Pick.tpl (.inl b))))

namespace Proj
variable {V W Z : World} {Γ Δ : Ctx V} {f x t : Tm} {A B T : Ty V} {i k : Nat}

abbrev prj (b : Bool) : Tpl V 2 := Pick.tpl (.inl b)

theorem mini (h : Proj Γ t A) : Mini Γ t A := by
  induction h with
  | var h => exact .var h
  | ap _ _ ih jh => exact .ap ih jh
  | lam h _ ih => exact .lam h ih
  | gen _ ih => exact .gen ih
  | inst b _ ih => exact .inst (.inl b) ih

theorem prj_sub (s : Sub V W) (b : Bool) :
    (prj b).sub (Sub.slots s 2) = prj b := by
  cases b <;> simp only [prj, Pick.tpl, Ty.sub, Sub.slots, Tpl.atom_run] <;>
    congr 1 <;> funext j <;> exact Fin.elim0 j

def Small (s : Sub V W) : Prop := ∀ ⦃n⦄ (x : V n), Allowed W (s x)

theorem Small.openAt (b : Bool) : Small (Sub.openAt (prj (V := V) b)) := by
  intro i x
  cases x with
  | old x => exact .var _
  | top => exact .prj _

theorem Small.lift {s : Sub V W} (h : Small s) (k : Nat) : Small (Sub.lift s k) := by
  intro i x
  cases x with
  | old x => exact (h x).ren Ren.wk
  | top => exact .var _

theorem sub (h : Proj Γ t A) (s : Sub V W) (hs : Small s) :
    Proj (Γ.map (Ty.sub s)) t (A.sub s) := by
  induction h generalizing W with
  | var e => exact .var (by simp [List.getElem?_map, e])
  | ap _ _ ih jh => exact .ap (ih s hs) (jh s hs)
  | lam ha _ ih => exact .lam (ha.sub s hs) (ih s hs)
  | gen _ ih =>
    apply Proj.gen
    simpa only [Ctx.sub_wk] using ih _ (hs.lift 2)
  | inst b _ ih =>
    rw [Ty.sub_open, prj_sub]
    exact .inst b (ih s hs)

theorem ren (h : Proj Γ t A) (r : Ren V W) : Proj (Γ.map (Ty.ren r)) t (A.ren r) := by
  let s : Sub V W := fun ⦃_⦄ x => Tpl.atom (r x)
  have he (a : Ty V) : a.ren r = a.sub s := by
    have e := Ty.ren_sub Sub.identity s (fun ⦃_⦄ x => x) r
      (by intro n x; exact Tpl.atom_ren _ _) a
    simpa only [Ty.sub_id, Ty.ren_id] using e
  simpa only [funext he] using h.sub s (fun _ _ => .var _)

theorem wk (h : Proj Γ t A) (k : Nat) : Proj (Ctx.wk Γ k) t (A.ren Ren.wk) :=
  h.ren Ren.wk

theorem replace_var (h : Proj Γ (.var i) B) (e : Γ[i]? = some T)
    (ht : Proj Δ t T) : Proj Δ t B := by
  generalize eq : Tm.var i = z at h
  induction h with
  | var h => cases eq; rw [e] at h; cases h; exact ht
  | ap | lam => contradiction
  | gen _ ih => exact .gen (ih (by simp [Ctx.wk, List.getElem?_map, e]) (ht.wk 2) eq)
  | inst b _ ih => exact .inst b (ih e ht eq)

private def LamBody (t : Tm) : {V : World} → Ctx V → Ty V → Prop
  | _, _, .app .. => False
  | _, Γ, .arr A B => Proj (A::Γ) t B
  | _, Γ, .all k A => LamBody t (Ctx.wk Γ k) A

private theorem LamBody.sub (h : LamBody t Γ A) (s : Sub V W) (hs : Small s) :
    LamBody t (Γ.map (Ty.sub s)) (A.sub s) := by
  induction A generalizing W with
  | app => contradiction
  | arr => exact Proj.sub h s hs
  | all k A ih =>
    simp only [Ty.sub, LamBody]
    rw [← Ctx.sub_wk]
    exact ih h _ (hs.lift k)

private theorem lamBody (h : Proj Γ (.lam t) A) : LamBody t Γ A := by
  generalize e : Tm.lam t = u at h
  induction h with
  | var | ap => contradiction
  | lam _ h _ => cases e; exact h
  | gen _ ih => exact ih e
  | inst b _ ih =>
    have hb := ih e
    rw [LamBody] at hb
    have aux := hb.sub _ (Small.openAt b)
    rwa [Ctx.open_wk] at aux

theorem inv_lam (h : Proj Γ (.lam t) (.arr A B)) : Proj (A::Γ) t B := h.lamBody

theorem inv_ap (h : Proj Γ (.ap f x) A) :
    ∃ U D, Proj Γ f (.arr U D) ∧ Proj Γ x U := by
  generalize e : Tm.ap f x = u at h
  induction h with
  | var | lam => contradiction
  | ap hf hx _ _ => cases e; exact ⟨_,_,hf,hx⟩
  | gen _ ih =>
    obtain ⟨U,D,hf,hx⟩ := ih e
    have hr := hf.sub _ (Small.openAt false)
    have ht := hx.sub _ (Small.openAt false)
    rw [Ctx.open_wk, Ty.sub] at hr
    rw [Ctx.open_wk] at ht
    exact ⟨_,_,hr,ht⟩
  | inst _ _ ih => exact ih e

/-- Keep a declaration for the argument while stripping final quantifiers.
A generic prefix must be retained until its projection is known. -/
private inductive Cut (t x : Tm) : {V : World} → Ctx V → Ty V → Prop where
  | base {V : World} {Γ : Ctx V} {T A : Ty V} :
      Proj Γ x T → Proj (T::Γ) t A → Cut t x Γ A
  | gen {V : World} {Γ : Ctx V} {A : Ty (Next V 2)} :
      Cut t x (Ctx.wk Γ 2) A → Cut t x Γ (.all 2 A)

private theorem Cut.sub (h : Cut t x Γ A) (s : Sub V W) (hs : Small s) :
    Cut t x (Γ.map (Ty.sub s)) (A.sub s) := by
  induction h generalizing W with
  | base hx ht => exact .base (hx.sub s hs) (ht.sub s hs)
  | gen _ ih =>
    apply Cut.gen
    simpa only [Ctx.sub_wk] using ih _ (hs.lift 2)

private theorem Cut.inst {A : Ty (Next V 2)} (h : Cut t x Γ (.all 2 A)) (b : Bool) :
    Cut t x Γ (A.sub (Sub.openAt (prj b))) := by
  cases h with
  | base hx ht => exact .base hx (.inst b ht)
  | gen h =>
    have aux := h.sub _ (Small.openAt b)
    rwa [Ctx.open_wk] at aux

private theorem toCut (h : Proj Γ (.ap (.lam t) x) A) : Cut t x Γ A := by
  generalize e : Tm.ap (.lam t) x = u at h
  induction h with
  | var | lam => contradiction
  | ap hf hx _ _ => cases e; exact .base hx hf.inv_lam
  | gen _ ih => exact .gen (ih e)
  | inst b _ ih => exact (ih e).inst b

theorem open_redex (h : Proj Γ (.ap (.lam t) x) (.arr A B)) :
    ∃ T, Proj Γ x T ∧ Proj (T::Γ) t (.arr A B) := by
  cases h.toCut with
  | base hx ht => exact ⟨_,hx,ht⟩

end Proj
end FomegaCollapse.Target
