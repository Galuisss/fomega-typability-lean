import FomegaCollapse.Height

/-! A simultaneous substitution has a small witness whenever its result
has small height. Replacing a template taller than that result does not
change any surviving occurrence. -/

namespace FomegaCollapse
variable {V W Z : World} {i k H : Nat}

theorem Ty.ht_le_ground (A : Ty V) (g : Ground V W) :
    A.ht ≤ (A.ground g).ht := by
  induction A generalizing W with
  | @app V n x a ih =>
    rw [Ty.ground, Ty.ht]
    generalize g x = v
    cases v with
    | val B =>
      simp only [Atom.run, fmax]
      exact B.ht_pos
    | var y =>
      simp only [Atom.run, Ty.ht]
      apply Nat.succ_le_succ
      apply fmax_le
      intro i
      exact Nat.le_trans (ih i g) (le_fmax (fun j => ((a j).ground g).ht) i)
  | arr A B ih jh =>
    simp only [Ty.ground, Ty.ht]
    have := ih g
    have := jh g
    omega
  | all k A ih => exact Nat.succ_le_succ (ih (Ground.lift g k))

theorem Tpl.ht_le_run (t : Tpl W i) (a : Fin i → Ty W) :
    t.ht ≤ (Tpl.run t a).ht := Ty.ht_le_ground ..

private def Retain (H : Nat) : Atom V i → Atom V i → Prop
  | .var x, v => v = .var x
  | .val A, v => A.ht ≤ H → v = .val A

private theorem Retain.ren {v w : Atom V i} (h : Retain H v w) (r : Ren V W) :
    Retain H (v.ren r) (w.ren r) := by
  cases v with
  | var x => simp only [Retain] at h; subst w; rfl
  | val A =>
    simp only [Retain, Atom.ren, Ty.ht_ren] at *
    intro ha
    rw [h ha]

private theorem ground_retain (A : Ty V) (g g' : Ground V W)
    (h : ∀ ⦃i⦄ (x : V i), Retain H (g x) (g' x))
    (ha : (A.ground g).ht ≤ H) : A.ground g' = A.ground g := by
  induction A generalizing W with
  | @app V n x a ih =>
    rw [Ty.ground] at ha
    rw [Ty.ground, Ty.ground]
    have hx := h x
    generalize g x = v at *
    cases v with
    | val B =>
      rw [hx ha]
      rfl
    | var y =>
      simp only [Retain] at hx
      rw [hx]
      congr 1
      funext j
      apply ih j g g' h
      simp only [Atom.run, Ty.ht] at ha
      have hj := le_fmax (fun i => ((a i).ground g).ht) j
      omega
  | arr A B ih jh =>
    simp only [Ty.ground, Ty.ht] at ha
    rw [Ty.ground, Ty.ground, ih g g' h (by omega), jh g g' h (by omega)]
  | all k A ih =>
    simp only [Ty.ground, Ty.ht] at ha
    rw [Ty.ground, Ty.ground]
    congr 1
    refine ih _ _ ?_ (by omega)
    intro n x
    cases x with
    | top => rfl
    | old y => exact Retain.ren (h y) Ren.wk

theorem Tpl.run_congr_small (t : Tpl W i) (a a' : Fin i → Ty W)
    (h : ∀ j, (a j).ht ≤ H → a' j = a j) (ht : (Tpl.run t a).ht ≤ H) :
    Tpl.run t a' = Tpl.run t a := by
  apply ground_retain _ _ _ _ ht
  intro n x
  cases x with
  | old x => rfl
  | hole j => exact fun hj => congrArg Atom.val (h j hj)

theorem Ty.sub_congr_small (A : Ty V) (s s' : Sub V W)
    (h : ∀ ⦃i⦄ (x : V i), (s x).ht ≤ H → s' x = s x)
    (ha : (A.sub s).ht ≤ H) : A.sub s' = A.sub s := by
  induction A generalizing W with
  | app x a ih =>
    rw [Ty.sub] at ha
    rw [Ty.sub, Ty.sub, h x (Nat.le_trans (Tpl.ht_le_run _ _) ha)]
    exact Tpl.run_congr_small _ _ _ (fun j => ih j s s' h) ha
  | arr A B ih jh =>
    simp only [Ty.sub, Ty.ht] at ha
    rw [Ty.sub, Ty.sub, ih s s' h (by omega), jh s s' h (by omega)]
  | all k A ih =>
    simp only [Ty.sub, Ty.ht] at ha
    rw [Ty.sub, Ty.sub]
    congr 1
    refine ih _ _ ?_ (by omega)
    intro n x hx
    cases x with
    | top => rfl
    | old y =>
      simp only [Sub.lift, Ty.ht_ren] at hx
      simp only [Sub.lift, h y hx]

def Sub.trim (s : Sub V W) (H : Nat) : Sub V W :=
  fun ⦃_⦄ x => if (s x).ht ≤ H then s x else .all 0 (.app .top Fin.elim0)

theorem Sub.trim_bd (s : Sub V W) (h : 2 ≤ H) : Sub.Bd (Sub.trim s H) H := by
  refine ⟨h, ?_⟩
  intro n x
  rw [Sub.trim]
  split
  · assumption
  · exact h

theorem Ty.sub_trim (A : Ty V) {s : Sub V W} (h : (A.sub s).ht ≤ H) :
    A.sub (Sub.trim s H) = A.sub s :=
  A.sub_congr_small s _ (fun ⦃_⦄ _ hx => ite_eq_left hx) h

end FomegaCollapse
