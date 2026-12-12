import FomegaCollapse.SourceEval

namespace FomegaCollapse.Frame
open Code
open Classical

variable {T : Type} [Inhabited T] {A : Frame T}
variable {V : List Kind} {j k : Kind} {ρ : Env T V} {e : Code}

theorem actEnv_cons (A : Frame T) (ρ : Env T V) (u : Dim) (x : Val T j) :
    A.actEnv (ρ.cons x) u = (A.actEnv ρ u).cons ((A.space j).act Dim.id u x) := by
  funext i y
  cases y <;> rfl

theorem close_app (A : Frame T) (f : Env T (j :: V) → Val T k) (ρ : Env T V)
    (u : Dim) {x : Val T j} (hx : (A.space j).ok Dim.id x) :
    A.close f ρ u x = f ((A.actEnv ρ u).cons x) := ite_eq_left hx

theorem fun_real {f : Dim → Val T j → Val T k} {p : Code}
    (hf : (A.space (.arr j k)).real Dim.id f p) :
    Fam.PiReal (A.space j) (fun _ _ => A.space k) Dim.id f p := by
  rw [A.pi] at hf
  exact hf

theorem fun_act (A : Frame T) (u : Dim) (f : Dim → Val T j → Val T k) (v : Dim)
    (x : Val T j) :
    (A.space (.arr j k)).act Dim.id u f v x = f (u ≫ᵈ v) x := by
  rw [A.pi]
  rfl

/-- Realization and naturality are proved together, since a lambda uses both
    properties of its body in the membership proof for the function space. -/
structure Tracks (A : Frame T) {V : List Kind} {k : Kind}
    (f : Env T V → Val T k) (p : Code) : Prop where
  real ⦃ρ : Env T V⦄ ⦃e : Code⦄ :
    A.EnvReal ρ e → (A.space k).real Dim.id (f ρ) (p •ₐ e)
  nat ⦃ρ : Env T V⦄ : A.EnvOk ρ → ∀ u, (A.space k).act Dim.id u (f ρ) = f (A.actEnv ρ u)

namespace Tracks

variable {f : Env T V → Val T k} {p : Code}

theorem ok (h : A.Tracks f p) (hρ : A.EnvOk ρ) : (A.space k).ok Dim.id (f ρ) := by
  obtain ⟨e, he⟩ := hρ.real
  exact ⟨_, h.real he⟩

theorem close {g : Env T (j :: V) → Val T k} (h : A.Tracks g p) :
    A.Tracks (k := .arr j k) (A.close g) (A.closeCode V p) where
  real := by
    intro σ a hσ
    rw [A.pi]
    apply Fam.pi_real.mpr
    constructor
    · intro v x q hx
      rw [A.real_at j _] at hx
      have hx' : (A.space j).ok Dim.id x := ⟨q,hx⟩
      rw [A.close_app _ _ _ hx']
      simpa [closeCode] using h.real ((hσ.act v).cons hx)
    · intro v w x hx
      rw [A.ok_at j _] at hx
      rw [A.act_at j (Dim.id ≫ᵈ v), A.close_app _ _ _ hx,
        A.close_app _ _ _ (A.act_ok w hx), h.nat ((hσ.ok.act v).cons hx),
        actEnv_cons, hσ.ok.act_comp]
    · intro v x hx
      rw [A.ok_at j _] at hx
      exact ite_eq_right hx
  nat := by
    intro σ hσ u
    funext v x
    rw [A.fun_act]
    simp only [Frame.close, hσ.act_comp]

end Tracks

theorem eval_tracks (A : Frame T) (a : Con V k) :
    A.Tracks (A.eval a) (A.evalCode a) := by
  induction a with
  | var x =>
    constructor
    · intro ρ e hρ
      exact hρ x
    · intro ρ hρ u
      rfl
  | ap f x hf hx =>
    constructor
    · intro ρ e hρ
      simpa [eval, evalCode] using (fun_real (hf.real hρ)).app Dim.id (hx.real hρ)
    · intro ρ hρ u
      obtain ⟨_,h⟩ := hf.ok hρ
      have eq := (fun_real h).nat Dim.id u (hx.ok hρ)
      erw [eval, eval, ← hf.nat hρ, ← hx.nat hρ, A.fun_act, Dim.comp_id]
      simpa only [Dim.id_comp] using eq
  | lam a ih => exact ih.close
  | arr a b ha hb =>
    constructor
    · intro ρ e hρ
      simpa [eval, evalCode] using A.arr_real (ha.real hρ) (hb.real hρ)
    · intro ρ hρ u
      simp only [eval, A.arr_nat u (ha.ok hρ) (hb.ok hρ), ha.nat hρ, hb.nat hρ]
      rfl
  | all j a ih =>
    constructor
    · intro ρ e hρ
      simpa [eval, evalCode] using A.all_real j (ih.close.real hρ)
    · intro ρ hρ u
      simp only [eval, A.all_nat j u (ih.close.ok hρ), ih.close.nat hρ]
      rfl

theorem eval_real (A : Frame T) (a : Con V k) (h : A.EnvReal ρ e) :
    (A.space k).real Dim.id (A.eval a ρ) (A.evalCode a •ₐ e) :=
  (A.eval_tracks a).real h

theorem eval_ok (A : Frame T) (a : Con V k) (h : A.EnvOk ρ) :
    (A.space k).ok Dim.id (A.eval a ρ) :=
  (A.eval_tracks a).ok h

theorem eval_nat (A : Frame T) (a : Con V k) (h : A.EnvOk ρ) (u : Dim) :
    (A.space k).act Dim.id u (A.eval a ρ) = A.eval a (A.actEnv ρ u) :=
  (A.eval_tracks a).nat h u

end FomegaCollapse.Frame
