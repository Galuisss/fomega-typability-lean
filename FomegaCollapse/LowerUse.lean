import FomegaCollapse.Bounded
import FomegaCollapse.LowerTrim

/-! When only the syntax of an inference matters, generalized parameters
can be renamed to existing names. This preserves the height exactly. -/

namespace FomegaCollapse
open Tm

namespace Lower
abbrev Supply (V : World) := ∀ n, V n
variable {V W : World} {k : Nat} {Γ : Ctx V}

def drop (r : Ren V W) (a : W k) : Ren (Next V k) W
  | _, .old x => r x
  | _, .top => a

theorem wk_drop (Γ : Ctx V) (r : Ren V W) (a : W k) :
    (Ctx.wk Γ k).map (Ty.ren (drop r a)) = Γ.map (Ty.ren r) := by
  simp only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk, drop]

theorem ctx_id (Γ : Ctx V) : Γ.map (Ty.ren (fun ⦃_⦄ x => x)) = Γ := by
  induction Γ <;> simp_all only [List.map_nil, List.map_cons, Ty.ren_id]

def shifted (w : Supply V) (r : Ren V W) : Supply W := fun n => r (w n)

end Lower
open Lower

variable {V W : World} {Γ Δ : Ctx V} {H i n : Nat} {A B : Ty V} {t f x : Tm}

theorem BHas.view_ap (h : BHas H Γ (.ap f x) A) (w : Supply V) :
    ∃ P Q, BHas H Γ f (.arr P Q) ∧ BHas H Γ x P := by
  suffices aux : ∀ {W : World} (_ : Supply W) (r : Ren V W),
      ∃ P Q, BHas H (Γ.map (Ty.ren r)) f (.arr P Q) ∧
             BHas H (Γ.map (Ty.ren r)) x P by
    simpa only [ctx_id] using aux w (fun ⦃_⦄ x => x)
  clear w
  generalize he : Tm.ap f x = t at h
  induction h with
  | var | lam => contradiction
  | ap hf hx _ _ =>
    intro W w r
    cases he
    exact ⟨_, _, hf.ren r, hx.ren r⟩
  | @gen _ _ _ k _ _ _ ih =>
    intro W w r
    simpa only [wk_drop] using ih he w (drop r (w k))
  | inst _ _ _ ih => exact ih he

theorem BHas.view_lam (h : BHas H Γ (.lam t) A) (w : Supply V) :
    ∃ P Q, BHas H (P::Γ) t Q := by
  suffices aux : ∀ {W : World} (_ : Supply W) (r : Ren V W),
      ∃ P Q, BHas H (P::Γ.map (Ty.ren r)) t Q by
    simpa only [ctx_id] using aux w (fun ⦃_⦄ x => x)
  clear w
  generalize he : Tm.lam t = t' at h
  induction h with
  | var | ap => contradiction
  | lam h _ _ =>
    intro W w r
    cases he
    exact ⟨_, _, h.ren r⟩
  | @gen _ _ _ k _ _ _ ih =>
    intro W w r
    simpa only [wk_drop] using ih he w (drop r (w k))
  | inst _ _ _ ih => exact ih he

def Tm.Uses : Tm → Nat → Prop
  | .var i, j => i = j
  | .ap f x, j => f.Uses j ∨ x.Uses j
  | .lam t, j => t.Uses (j+1)

theorem Has.reindex (ht : Has Γ t A) (r : Nat → Nat)
    (hr : ∀ i T, Γ[i]? = some T → t.Uses i → Δ[r i]? = some T) :
    Has Δ (t.ren r) A := by
  induction ht generalizing r with
  | var h => exact Has.var (hr _ _ h rfl)
  | ap hf hx ih jh =>
    exact .ap (ih r fun i T e u => hr i T e (.inl u))
      (jh r fun i T e u => hr i T e (.inr u))
  | lam h ih =>
    apply Has.lam
    apply ih (Tm.up r)
    intro i T hi u
    cases i with
    | zero => exact hi
    | succ i => exact hr i T hi u
  | gen h ih =>
    apply Has.gen
    apply ih r
    intro i T hi u
    simp only [Ctx.wk, List.getElem?_map, Option.map_eq_some_iff] at *
    obtain ⟨U, hu, rfl⟩ := hi
    exact ⟨U, hr _ _ hu u, rfl⟩
  | inst C h ih => exact .inst C (ih r hr)

theorem Has.single (ht : Has [B] t A) (hx : Has Γ x B) :
    Has Γ (t.sub (Tm.first x)) A := by
  apply ht.cut
  intro i T hi
  cases i with
  | zero =>
    have e : B = T := by simpa using hi
    exact e ▸ hx
  | succ i => simp at hi

namespace Lower

theorem square_only {P : Ty V} (h : Has (P::A::Γ) (square (.var 1)) B) :
    Has [A] (square (.var 0)) B := by
  apply h.reindex (fun _ => 0)
  intro i T hi hu
  simp [Tm.Uses, square, Tm.ren] at hu
  have : i = 1 := by omega
  subst i
  exact hi

theorem finish_only {P : Ty V} (h : Has (P::A::Γ) (.ap (.var 1) K) B) :
    Has [A] (.ap (.var 0) K) B := by
  apply h.reindex (fun _ => 0)
  intro i T hi hu
  simp [Tm.Uses, K] at hu
  have : i = 1 := by omega
  subst i
  exact hi

theorem ren_after_sub (s : Nat → Tm) (r : Nat → Nat) (t : Tm) :
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  induction t generalizing s r with
  | var => rfl
  | ap _ _ ih jh => simp only [Tm.sub, Tm.ren, ih, jh]
  | lam t ih =>
    simp only [Tm.sub, Tm.ren, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Tm.lift, Tm.ren_ren]
      rfl

theorem square_sub (s : Nat → Tm) (t : Tm) : (square t).sub s = square (t.sub s) := by
  simp only [square, Tm.sub, Tm.sub_ren, ren_after_sub]
  rfl

def body (n : Nat) := Tm.ap (Nat.repeat square n (.var 0)) K

theorem body_square (n : Nat) : (body n).sub (Tm.first (square (.var 0))) = body (n+1) := by
  have h : (Nat.repeat square n (.var 0)).sub (Tm.first (square (.var 0))) =
      Nat.repeat square (n+1) (.var 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (square_sub _ _).trans (congrArg square ih)
  rw [body, Tm.sub, h]; rfl

theorem body_seed (n : Nat) : (body n).sub (Tm.first D) = .ap (chain 1 n) K := by
  have h : (Nat.repeat square n (.var 0)).sub (Tm.first D) = chain 1 n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (square_sub _ _).trans (congrArg square ih)
  rw [body, Tm.sub, h]; rfl

end Lower
end FomegaCollapse
