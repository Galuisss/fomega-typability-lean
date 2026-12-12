import FomegaCollapse.SourceFrame

namespace FomegaCollapse.Frame
open Code
open Classical

variable {T : Type} [Inhabited T] (A : Frame T)
variable {V W : List Kind} {j k : Kind}

def EnvReal (ρ : Env T V) (p : Code) : Prop :=
  ∀ ⦃i⦄ (x : KVar V i), (A.space i).real Dim.id (ρ x) (x.code •ₐ p)

def EnvOk (ρ : Env T V) : Prop :=
  ∀ ⦃i⦄ (x : KVar V i), (A.space i).ok Dim.id (ρ x)

def actEnv (ρ : Env T V) (u : Dim) : Env T V :=
  fun ⦃i⦄ x => (A.space i).act Dim.id u (ρ x)

def actEnvCode : List Kind → Code
  | [] => cl% (fun _e _u => I)
  | i :: V => cl% (fun e u => pair
      (Fam.actCode (A.code i) •ₐ ofDim Dim.id •ₐ u •ₐ (fst •ₐ e))
      (actEnvCode V •ₐ (snd •ₐ e) •ₐ u))

noncomputable def close (f : Env T (j :: V) → Val T k) (ρ : Env T V) :
    Dim → Val T j → Val T k :=
  fun u x => if (A.space j).ok Dim.id x then f ((A.actEnv ρ u).cons x) else default

noncomputable def eval : {V : List Kind} → {k : Kind} → Con V k → Env T V → Val T k
  | _, _, .var x, ρ => ρ x
  | _, _, .ap f a, ρ => eval f ρ Dim.id (eval a ρ)
  | _, _, .lam a, ρ => A.close (eval a) ρ
  | _, _, .arr a b, ρ => A.arr (eval a ρ) (eval b ρ)
  | _, _, .all j a, ρ => A.all j (A.close (eval a) ρ)

def closeCode (V : List Kind) (f : Code) : Code :=
  cl% (fun e u x => f •ₐ pair x (A.actEnvCode V •ₐ e •ₐ u))

def evalCode : {V : List Kind} → {k : Kind} → Con V k → Code
  | _, _, .var x => x.code
  | _, _, .ap f a =>
    cl% (fun e => evalCode f •ₐ e •ₐ ofDim Dim.id •ₐ (evalCode a •ₐ e))
  | V, _, .lam a => A.closeCode V (evalCode a)
  | _, _, .arr a b =>
    cl% (fun e => A.arrCode •ₐ (evalCode a •ₐ e) •ₐ (evalCode b •ₐ e))
  | V, _, .all j a => cl% (fun e => A.allCode j •ₐ (A.closeCode V (evalCode a) •ₐ e))

theorem real_at (k : Kind) (u : Dim) :
    (A.space k).real u = (A.space k).real Dim.id := by
  have e := congrArg (fun (X : Fam (Val T k)) => X.real Dim.id) (A.stable k u)
  simpa only [Fam.pull, Dim.comp_id] using e

theorem ok_at (k : Kind) (u : Dim) (x : Val T k) :
    (A.space k).ok u x ↔ (A.space k).ok Dim.id x := by
  unfold Fam.ok
  rw [A.real_at k u]

theorem act_at (k : Kind) (u : Dim) :
    (A.space k).act u = (A.space k).act Dim.id := by
  have e := congrArg (fun (X : Fam (Val T k)) => X.act Dim.id) (A.stable k u)
  simpa only [Fam.pull, Dim.comp_id] using e

theorem act_comp (u v : Dim) {x : Val T k} (h : (A.space k).ok Dim.id x) :
    (A.space k).act Dim.id v ((A.space k).act Dim.id u x) =
      (A.space k).act Dim.id (u ≫ᵈ v) x := by
  have e := (A.valid k).laws.comp u v h
  rw [A.act_at k (Dim.id ≫ᵈ u)] at e
  exact e

theorem act_ok (u : Dim) {x : Val T k} (h : (A.space k).ok Dim.id x) :
    (A.space k).ok Dim.id ((A.space k).act Dim.id u x) :=
  (A.ok_at k _ _).mp ((A.valid k).tr.act_ok u h)

variable {A} {ρ : Env T V} {p : Code}

theorem EnvReal.ok (h : A.EnvReal ρ p) : A.EnvOk ρ := fun _ x => ⟨_, h x⟩

theorem EnvReal.cons (h : A.EnvReal ρ p) {x : Val T j} {q : Code}
    (hx : (A.space j).real Dim.id x q) :
    A.EnvReal (ρ.cons x) (pair q p) := by
  intro i y
  cases y with
  | top => simpa only [Env.cons_top, KVar.code_top] using hx
  | old y => simpa only [Env.cons_old, KVar.code_old, snd_pair] using h y

theorem EnvReal.drop {σ : Env T (j :: V)} (h : A.EnvReal σ p) :
    A.EnvReal σ.drop (snd •ₐ p) := by
  intro i x
  simpa only [Env.drop, KVar.code_old] using h (.old x)

theorem EnvOk.real (h : A.EnvOk ρ) : ∃ p, A.EnvReal ρ p := by
  induction V with
  | nil => exact ⟨I, by intro i x; cases x⟩
  | cons j V ih =>
    obtain ⟨p, hp⟩ := ih (ρ := ρ.drop) (fun _ x => h (.old x))
    obtain ⟨q, hq⟩ := h .top
    refine ⟨pair q p, ?_⟩
    simpa only [Env.cons_eta] using hp.cons hq

theorem EnvOk.cons (h : A.EnvOk ρ) {x : Val T j} (hx : (A.space j).ok Dim.id x) :
    A.EnvOk (ρ.cons x) := by
  intro i y
  cases y with
  | top => exact hx
  | old y => exact h y

theorem EnvOk.act (h : A.EnvOk ρ) (u : Dim) :
    A.EnvOk (A.actEnv ρ u) := fun _ x => A.act_ok u (h x)

theorem EnvReal.act (h : A.EnvReal ρ p) (u : Dim) :
    A.EnvReal (A.actEnv ρ u) (A.actEnvCode V •ₐ p •ₐ ofDim u) := by
  induction V generalizing p with
  | nil => intro i x; cases x
  | cons j V ih =>
    intro i y
    cases y with
    | top =>
      have e := (A.valid j).tr.act u (h .top)
      rw [A.real_at j (Dim.id ≫ᵈ u)] at e
      simpa [actEnvCode, actEnv, KVar.code] using e
    | old y =>
      have e := ih h.drop y
      simpa [actEnvCode, actEnv, Env.drop] using e

theorem EnvOk.act_id (h : A.EnvOk ρ) : A.actEnv ρ Dim.id = ρ := by
  funext i x
  exact (A.valid i).laws.id (h x)

theorem EnvOk.act_comp (h : A.EnvOk ρ) (u v : Dim) :
    A.actEnv (A.actEnv ρ u) v = A.actEnv ρ (u ≫ᵈ v) := by
  funext i x
  exact A.act_comp u v (h x)

end FomegaCollapse.Frame
