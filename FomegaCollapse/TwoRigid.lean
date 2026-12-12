import FomegaCollapse.TwoRigidShape
import FomegaCollapse.TwoExample

/-! The first jump needs instantiation by variables. Projection-only
instantiation forces a fixed result for the middle function in D D K.
That function both composes with itself and adds two lambdas. -/

namespace FomegaCollapse.TwoRigid
open Target Tm

variable {V W : World} {Γ Δ : Ctx V} {x : Tm} {i : Nat} {A B C T : Ty V}

/-- Length of the visible right arrow spine, ignoring every quantifier. -/
def depth : {V : World} → Ty V → Nat
  | _, .app .. => 0
  | _, .arr _ B => depth B + 1
  | _, .all _ A => depth A

theorem depth_ren (r : Ren V W) (A : Ty V) : depth (A.ren r) = depth A := by
  induction A generalizing W with
  | app => rfl
  | arr _ _ _ ih => exact congrArg Nat.succ (ih r)
  | all _ _ ih => exact ih (Ren.lift r _)

theorem depth_sub (s : Sub V W) (A : Ty V) : depth A ≤ depth (A.sub s) := by
  induction A generalizing W with
  | app => exact Nat.zero_le _
  | arr _ _ _ ih => exact Nat.succ_le_succ (ih s)
  | all _ _ ih => exact ih (Sub.lift s _)

private theorem replace_var (h : Has Γ (.var i) A) (e : Γ[i]? = some T)
    (ht : Has Δ x T) : Has Δ x A := by
  generalize eq : Tm.var i = t at h
  induction h with
  | var j => cases eq; rw [e] at j; cases j; exact ht
  | ap | lam => contradiction
  | gen _ ih => exact .gen (ih (by simp [Ctx.wk, List.getElem?_map,e]) (ht.wk _) eq)
  | inst b _ ih => exact .inst b (ih e ht eq)

private theorem var_depth (h : Has Γ (.var i) A) (e : Γ[i]? = some T) :
    depth T ≤ depth A := by
  generalize eq : Tm.var i = t at h
  induction h with
  | var j => cases eq; rw [e] at j; cases j; exact Nat.le_refl _
  | ap | lam => contradiction
  | @gen V Γ t k A _ ih =>
    have low := ih (T := T.ren Ren.wk) (by simp [Ctx.wk, List.getElem?_map,e]) eq
    rwa [depth_ren] at low
  | @inst _ _ _ _ A b _ ih => exact Nat.le_trans (ih e eq) (depth_sub (Sub.openAt b) A)

private theorem result_depth (h : Has Γ (.ap (.var i) x) A) (e : Γ[i]? = some T)
    (ht : Tail C T) : depth C ≤ depth A := by
  generalize eq : Tm.ap (.var i) x = t at h
  induction h with
  | var | lam => contradiction
  | ap hf _ _ _ =>
    cases eq
    have he := ht.var e hf
    rw [Tail] at he
    exact Nat.le_of_eq (congrArg depth he.symm)
  | gen _ ih =>
    have low := ih (by simp [Ctx.wk, List.getElem?_map,e]) (ht.ren Ren.wk) eq
    rwa [depth_ren] at low
  | @inst _ _ _ _ A b _ ih => exact Nat.le_trans (ih e ht eq) (depth_sub (Sub.openAt b) A)

/-- A constant-returning lambda adds one visible arrow, even in the
presence of arbitrarily many type quantifiers. -/
private theorem lam_depth {n : Nat} (h : Has Γ (Nat.repeat Tm.lam n (.var (i+n))) A)
    (e : Γ[i]? = some T) : depth T + n ≤ depth A := by
  induction A generalizing n i with
  | app v a =>
    cases n with
    | zero => exact var_depth h e
    | succ n => exact False.elim (Has.body (t := Nat.repeat Tm.lam n (.var (i+(n+1)))) h)
  | arr U B _ ih =>
    cases n with
    | zero => exact var_depth h e
    | succ n =>
      rw [show i+(n+1) = i+1+n by omega] at h
      exact Nat.succ_le_succ (ih (n := n) (i := i+1) h.inv_lam e)
  | all k B ih =>
    have low := ih h.expand (i := i) (T := T.ren Ren.wk)
      (by simp [Ctx.wk, List.getElem?_map,e])
    rwa [depth_ren] at low

private theorem DK_depth (h : Has Γ (.ap D K) (.arr A B)) :
    depth A + 2 ≤ depth B := by
  have hx := h.steps ((Steps.D_ap K).trans (Steps.chain_normal 0 1))
  exact lam_depth (i := 0) (n := 2) hx.inv_lam rfl

/-- The intermediate type would allow a self-composition while all of
its arrows end at the same type. -/
theorem incompatible (ht : Tail C T) (hd : Has Γ D (.arr T B))
    (hk : Has Γ (.ap D K) T) : False := by
  obtain ⟨Z,r,P,Q,_,body⟩ := hd.inv_lam.body.opening
  obtain ⟨U,H,hf,hx⟩ := body.inv_ap
  have eq := (ht.ren r).var (i := 1) rfl hf
  rw [Tail] at eq
  have h₁ := result_depth hx (T := T.ren r) rfl (ht.ren r)
  have h₂ := DK_depth (replace_var hf rfl (hk.ren r))
  rw [eq] at h₂
  omega

theorem no_DDK : ¬ Proj Γ (.ap (.ap D D) K) A := by
  intro h
  obtain ⟨B,_,hdd,hk⟩ := h.inv_ap
  obtain ⟨U,hd,body⟩ := hdd.open_redex
  obtain ⟨T,_,hf,hx⟩ := body.inv_lam.inv_ap
  obtain ⟨C,_,ht⟩ := fixed_result hx (i := 1) rfl hd
  have hk' : Has (U::Γ) K B := hk.mini.has.rename Nat.succ (by intros; assumption)
  have hdk : Has Γ (.ap D K) T := (hx.mini.has.beta hk').beta hd.mini.has
  exact incompatible ht (hf.replace_var rfl hd).mini.has hdk

theorem first_jump :
    Mini [] (.ap (.ap D D) K) (TwoExample.Y OnlyBase.b (.inl true)) ∧
    ∀ (V : World) (Γ : Ctx V) (A : Ty V), ¬ Proj Γ (.ap (.ap D D) K) A :=
  ⟨TwoExample.DDK, fun _ _ _ => no_DDK⟩

end FomegaCollapse.TwoRigid
