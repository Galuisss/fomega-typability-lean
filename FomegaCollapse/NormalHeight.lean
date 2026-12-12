import FomegaCollapse.SpineNormal
import FomegaCollapse.Measured
import FomegaCollapse.Bounded
import FomegaCollapse.FirstRead

namespace FomegaCollapse
open Target

/-- A variable head with its entire list of arguments counts as one node. -/
def Con.treeHeight : {V : List Kind} → {k : Kind} → Con V k → Nat
  | _, _, .var _ => 1
  | _, _, .ap f x => max f.treeHeight (x.treeHeight + 1)
  | _, _, .lam a => a.treeHeight + 1
  | _, _, .arr a b => max a.treeHeight b.treeHeight + 1
  | _, _, .all _ a => a.treeHeight + 1

def normalHeight : Weight := fun a => (Spine.nf a).treeHeight

variable {V : World} {K L : List Kind} {n r H : Nat} {A B : Con K .star}

theorem normalHeight_conv (h : A.Conv B) : normalHeight A = normalHeight B :=
  congrArg Con.treeHeight (Spine.nf_eq h)

@[simp] theorem treeHeight_ren {k} (a : Con K k) (ρ : KRen K L) :
    (a.ren ρ).treeHeight = a.treeHeight := by
  induction a generalizing L <;> simp_all only [Con.treeHeight, Con.ren]

@[simp] theorem normalHeight_ren (a : Con K .star) (ρ : KRen K L) :
    normalHeight (a.ren ρ) = normalHeight a := by simp [normalHeight]

@[simp] theorem normalHeight_arr (a b : Con K .star) :
    normalHeight (.arr a b) = max (normalHeight a) (normalHeight b) + 1 := by
  simp [normalHeight, Con.treeHeight]

@[simp] theorem normalHeight_all {i : Kind} (a : Con (i :: K) .star) :
    normalHeight (.all i a) = normalHeight a + 1 := by
  simp [normalHeight, Con.treeHeight]

private theorem height_sat (f : Con K (arity n)) (a : Fin n → Con K .star)
    (h : 1 ≤ f.treeHeight) :
    (sat f a).treeHeight =
      max f.treeHeight (fmax n (fun i => (a i).treeHeight) + 1) := by
  induction n with
  | zero => exact (Nat.max_eq_left h).symm
  | succ n ih =>
    have e : 1 ≤ (Con.ap (j := .star) (k := arity n) f (a 0)).treeHeight :=
      Nat.le_trans h (Nat.le_max_left _ _)
    rw [sat, ih _ _ e, fmax]
    change max (max f.treeHeight ((a 0).treeHeight+1)) _ = _
    omega

private theorem height_read (p : Names V K) (A : Ty V) : (read p A).treeHeight = A.ht := by
  induction A generalizing K with
  | app x a ih =>
    rw [Target.read,height_sat (.var (p x)) (fun i => Target.read p (a i)) (Nat.le_refl 1),Con.treeHeight,Ty.ht]
    simp only [fun i => ih i p]
    omega
  | arr _ _ ih jh => simp only [Target.read,Con.treeHeight,Ty.ht,ih p,jh p]
  | all k _ ih => simp only [Target.read,Con.treeHeight,Ty.ht,ih (p.up k)]

private theorem safe_sat (f : Con K (arity n)) (a : Fin n → Con K .star)
    (hf : Spine.Safe 0 f) (hn : ¬ Spine.Head f) (ha : ∀ i, Spine.Safe 0 (a i)) :
    Spine.Safe 0 (sat f a) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    refine ih (.ap f (a 0)) (fun i => a i.succ) ⟨hf, ha 0, ?_⟩ (by intro e; exact e.elim)
      (fun i => ha i.succ)
    exact fun e => (hn e).elim

theorem safe_read (p : Names V K) (A : Ty V) : Spine.Safe 0 (read p A) := by
  induction A generalizing K with
  | app x a ih => exact safe_sat _ _ trivial id (fun i => ih i p)
  | arr _ _ ih jh => exact ⟨ih p,jh p⟩
  | all k _ ih => exact ih (p.up k)

@[simp] theorem normalHeight_read (p : Names V K) (A : Ty V) :
    normalHeight (read p A) = A.ht := by
  rw [normalHeight,Spine.nf_of_safe (safe_read p A),height_read]

/-- Translation of a bounded first-order derivation keeps exactly the same
height bound after normalizing the explicit instantiation redexes. -/
theorem BHas.measured {Γ : Ctx V} {t : Tm} {A : Ty V}
    (ht : BHas H Γ t A) (p : Names V K) :
    Measured normalHeight 1 H (Γ.map (read p)) t (read p A) := by
  induction ht generalizing K with
  | var hx ha =>
    exact .var (by simp [List.getElem?_map,hx]) (read_fits ..) (by simpa using ha)
  | ap hf hx ih jh =>
    refine .ap (ih p) (jh p) ?_
    have := hf.ht
    rw [normalHeight_read]
    rw [Ty.ht] at this
    omega
  | lam _ ha ih =>
    exact .lam (ih p) (read_fits ..) (by simpa only [normalHeight_arr, normalHeight_read, Ty.ht] using ha)
  | @gen V Γ t n a _ ha ih =>
    refine .gen ?_ (arity_le n) (by simpa only [normalHeight_all, normalHeight_read, Ty.ht] using ha)
    have e (T : Ty V) := read_ren p (p.up n) Ren.wk KRen.wk (by intros; rfl) T
    simpa only [Ctx.wk, OCtx.wk, List.map_map, Function.comp_def, e] using ih (p.up n)
  | @inst V Γ m n A t _ ha ih =>
    have hc := read_open p t A
    refine .conv (.inst (readTpl p t) (ih p) (readTpl_fits p t) ?_) hc (read_fits ..) ?_
    · rwa [normalHeight_conv hc, normalHeight_read]
    · rwa [normalHeight_read]

end FomegaCollapse
