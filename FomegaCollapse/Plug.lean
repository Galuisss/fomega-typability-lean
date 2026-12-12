import FomegaCollapse.Renaming

namespace FomegaCollapse
variable {V W Z U : World} {n k : Nat}

def Atom.ground (g : Ground V W) : Atom V n → Atom W n
  | .var x => g x
  | .val A => .val (A.ground g)

theorem Atom.ground_run (g : Ground V W) (x : Atom V n) (a : Fin n → Ty V) :
    (x.run a).ground g = (x.ground g).run (fun i => (a i).ground g) := by
  cases x <;> rfl

theorem Ty.ground_ground (g : Ground V W) (h : Ground W Z) (A : Ty V) :
    (A.ground g).ground h = A.ground (fun ⦃_⦄ x => (g x).ground h) := by
  induction A generalizing W Z with
  | app x a ih => simp only [ground, Atom.ground_run, ih]
  | arr A B ih jh => simp only [ground, ih, jh]
  | all k A ih =>
    simp only [ground, ih]
    congr 2
    funext i x
    cases x with
    | top => rfl
    | old x =>
      simp only [Ground.lift]
      cases g x with
      | var => rfl
      | val B =>
        simp only [Atom.ren, Atom.ground]
        congr 1
        symm
        exact Ty.ren_ground h (Ground.lift h k) Ren.wk Ren.wk (by intros; rfl) _

theorem Ty.ground_after_ren (r : Ren V W) (g : Ground W Z) (A : Ty V) :
    (A.ren r).ground g = A.ground (fun ⦃_⦄ x => g (r x)) := by
  symm
  have aux := Ty.ren_ground (fun ⦃_⦄ x => g (r x)) g r (fun ⦃_⦄ x => x) (by
    intro n x
    cases g (r x) <;> simp only [Atom.ren, Ty.ren_id]) A
  simpa only [Ty.ren_id] using aux

theorem Tpl.ground_run (r : Ren V W) (g : Ground W V)
    (e : ∀⦃n⦄ (x : V n), g (r x) = .var x) (t : Tpl V n) (a : Fin n → Ty W) :
    (Tpl.run (t.ren (Ren.slots r n)) a).ground g =
      Tpl.run t (fun i => (a i).ground g) := by
  simp only [Tpl.run, Ty.ground_ground, Ty.ground_after_ren]
  congr 1
  funext m x
  cases x with
  | old x => exact e x
  | hole => rfl

private def bridge (r : Ren U Z) (g : Ground Z U) (s : Sub W U) :
    {n : Nat} → Atom W n → Tpl Z n → Prop
  | n, .var x, t => t = (s x).ren (Ren.slots r n)
  | _, .val A, t => ∃ y : Z 0, t = Tpl.atom y ∧ g y = .val (A.sub s)

private theorem bridge.lift (r : Ren U Z) (g : Ground Z U) (s : Sub W U)
    (k : Nat) (p : Atom W n) (q : Tpl Z n)
    (h : bridge r g s p q) :
    bridge (Ren.lift r k) (Ground.lift g k) (Sub.lift s k)
      (p.ren Ren.wk) (q.ren (Ren.slots Ren.wk n)) := by
  cases p with
  | var x =>
    simp only [bridge] at h
    subst q
    simp only [Atom.ren, bridge, Ren.wk, Sub.lift, Ty.ren_ren]
    congr 1
    funext i y
    cases y <;> rfl
  | val A =>
    obtain ⟨y, rfl, hy⟩ := h
    refine ⟨.old y, Tpl.atom_ren _ _, ?_⟩
    simp only [Ground.lift, hy, Atom.ren, Ty.sub_wk]

private theorem sub_ground (g : Ground V W) (h : Ground Z U) (r : Ren U Z)
    (s : Sub W U) (t : Sub V Z)
    (retract : ∀⦃n⦄ (x : U n), h (r x) = Atom.var x)
    (e : ∀⦃n⦄ (x : V n), bridge r h s (g x) (t x))
    (A : Ty V) :
    (A.ground g).sub s = (A.sub t).ground h := by
  induction A generalizing W Z U with
  | app x a ih =>
    rw [Ty.ground, Ty.sub]
    have hx := e x
    generalize g x = w at *
    cases w with
    | var y =>
      simp only [bridge] at hx
      rw [hx, Tpl.ground_run r h retract]
      simp only [Atom.run, Ty.sub, fun i => ih i g h r s t retract e]
    | val B =>
      obtain ⟨y, hy, hh⟩ := hx
      rw [hy, Tpl.atom_run, Ty.ground, hh]
      rfl
  | arr A B ih jh =>
    simp only [Ty.ground, Ty.sub, ih g h r s t retract e, jh g h r s t retract e]
  | all k A ih =>
    simp only [Ty.ground, Ty.sub]
    congr 1
    apply ih _ _ (Ren.lift r k)
    · intro n x
      cases x with
      | old x => simp only [Ren.lift, Ground.lift, retract, Atom.ren, Ren.wk]
      | top => rfl
    · intro n x
      cases x with
      | top => exact (Tpl.atom_ren (Ren.lift r k) Next.top).symm
      | old x => exact bridge.lift _ _ _ _ _ _ (e x)

def Sub.slots (s : Sub V W) (n : Nat) : Sub (Slots V n) (Slots W n)
  | m, .old x => (s x).ren (Ren.slots Ren.base m)
  | _, .hole i => Tpl.atom (.hole i)

theorem Tpl.sub_run (s : Sub V W) (t : Tpl V n) (a : Fin n → Ty V) :
    (Tpl.run t a).sub s =
      Tpl.run (t.sub (Sub.slots s n)) (fun i => (a i).sub s) := by
  apply sub_ground _ _ Ren.base
  · intros; rfl
  · intro m x
    cases x with
    | old => rfl
    | hole i => exact ⟨.hole i, rfl, rfl⟩

end FomegaCollapse
