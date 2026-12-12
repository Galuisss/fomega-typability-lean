import FomegaCollapse.SourceSound

namespace FomegaCollapse.Frame

variable {T : Type} [Inhabited T] (A : Frame T)
variable {V W : List Kind} {j k : Kind} {ρ : Env T V}

theorem close_congr {f : Env T (j :: V) → Val T k} {g : Env T (j :: W) → Val T k}
    {σ : Env T W}
    (h : ∀ (u : Dim) (x : Val T j), (A.space j).ok Dim.id x →
      f ((A.actEnv ρ u).cons x) = g ((A.actEnv σ u).cons x)) :
    A.close f ρ = A.close g σ := by
  funext u x
  unfold close
  split
  · exact h u x ‹_›
  · rfl

theorem actEnv_ren (σ : Env T W) (r : KRen V W) (u : Dim) (x : Val T j) :
    ((A.actEnv σ u).cons x).ren (r.lift j) = (A.actEnv (σ.ren r) u).cons x := by
  funext i y
  cases y <;> rfl

theorem eval_ren (a : Con V k) (r : KRen V W) (σ : Env T W) :
    A.eval (a.ren r) σ = A.eval a (σ.ren r) := by
  induction a generalizing W with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => erw [Con.ren, eval, eval, ih, jh]
  | lam a ih =>
    rw [Con.ren, eval, eval]
    apply A.close_congr
    intro u x _
    rw [ih, actEnv_ren]
  | all i a ih =>
    rw [Con.ren, eval, eval]
    apply congrArg (A.all i)
    apply A.close_congr
    intro u x _
    rw [ih, actEnv_ren]

@[simp] theorem eval_wk (a : Con V k) (ρ : Env T V) (x : Val T j) :
    A.eval (a.ren KRen.wk) (ρ.cons x) = A.eval a ρ := by
  rw [eval_ren]
  rfl

noncomputable def subEnv (σ : Env T W) (s : KSub V W) : Env T V :=
  fun ⦃_⦄ y => A.eval (s y) σ

theorem subEnv_lift {σ : Env T W} (hσ : A.EnvOk σ) (s : KSub V W)
    (u : Dim) (x : Val T j) :
    A.subEnv ((A.actEnv σ u).cons x) (s.lift j) =
      (A.actEnv (A.subEnv σ s) u).cons x := by
  funext i y
  cases y with
  | top => rfl
  | old y =>
    simp only [subEnv, KSub.lift, eval_wk, Env.cons_old, actEnv]
    exact (A.eval_nat (s y) hσ u).symm

/-- Interpretation commutes with arbitrary simultaneous substitution. -/
theorem eval_sub (a : Con V k) (s : KSub V W) {σ : Env T W} (hσ : A.EnvOk σ) :
    A.eval (a.sub s) σ = A.eval a (A.subEnv σ s) := by
  induction a generalizing W with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => erw [Con.sub, eval, eval, ih _ hσ, jh _ hσ]
  | lam a ih =>
    rw [Con.sub, eval, eval]
    apply A.close_congr
    intro u x hx
    rw [ih _ ((hσ.act u).cons hx), A.subEnv_lift hσ]
  | all i a ih =>
    rw [Con.sub, eval, eval]
    apply congrArg (A.all i)
    apply A.close_congr
    intro u x hx
    rw [ih _ ((hσ.act u).cons hx), A.subEnv_lift hσ]

theorem eval_open (a : Con (j :: V) k) (b : Con V j) (hρ : A.EnvOk ρ) :
    A.eval (a.openAt b) ρ = A.eval a (ρ.cons (A.eval b ρ)) := by
  rw [Con.openAt, A.eval_sub _ _ hρ]
  congr 1
  funext i x
  cases x <;> rfl

theorem eval_beta (a : Con (j :: V) k) (b : Con V j) (hρ : A.EnvOk ρ) :
    A.eval (.ap (.lam a) b) ρ = A.eval (a.openAt b) ρ := by
  erw [eval, eval, A.close_app _ _ _ (A.eval_ok b hρ), hρ.act_id, A.eval_open _ _ hρ]

theorem eval_conv {a b : Con V k} (e : Con.Conv a b) (hρ : A.EnvOk ρ) :
    A.eval a ρ = A.eval b ρ := by
  induction e with
  | refl => rfl
  | symm _ ih => exact (ih hρ).symm
  | trans _ _ ih jh => exact (ih hρ).trans (jh hρ)
  | ap _ _ ih jh | arr _ _ ih jh => erw [eval, eval, ih hρ, jh hρ]
  | lam _ ih =>
    rw [eval, eval]
    apply A.close_congr
    intro u x hx
    exact ih ((hρ.act u).cons hx)
  | @all V i a b _ ih =>
    rw [eval, eval]
    apply congrArg (A.all i)
    apply A.close_congr
    intro u x hx
    exact ih ((hρ.act u).cons hx)
  | beta a b => exact A.eval_beta a b hρ

end FomegaCollapse.Frame
