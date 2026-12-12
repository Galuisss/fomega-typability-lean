import FomegaCollapse.Types

namespace FomegaCollapse
variable {V W Z U : World} {n k : Nat}

def Ren.base : Ren V (Slots V n) := fun ⦃_⦄ x => .old x

theorem Tpl.atom_ren (r : Ren V W) (x : V n) :
    (Tpl.atom x).ren (Ren.slots r n) = Tpl.atom (r x) := by
  simp only [Tpl.atom, Ty.ren, Ren.slots]
  congr 1
  funext i
  congr 1
  funext j
  exact Fin.elim0 j

theorem Atom.ren_run (r : Ren V W) (x : Atom V n) (a : Fin n → Ty V) :
    (x.run a).ren r = (x.ren r).run (fun i => (a i).ren r) := by
  cases x <;> rfl

theorem Ty.ren_ground (g : Ground V W) (h : Ground Z U)
    (r : Ren V Z) (s : Ren W U)
    (e : ∀⦃n⦄ (x : V n), (g x).ren s = h (r x)) (A : Ty V) :
    (A.ground g).ren s = (A.ren r).ground h := by
  induction A generalizing W Z U with
  | app x a ih =>
    simp only [ground, ren, Atom.ren_run, e, fun i => ih i g h r s e]
  | arr A B ih jh => simp only [ground, ren, ih g h r s e, jh g h r s e]
  | all k A ih =>
    simp only [ground, ren]
    congr 1
    apply ih
    intro n x
    cases x with
    | top => rfl
    | old x =>
      simp only [Ground.lift, Ren.lift, ← e]
      cases g x <;> simp only [Atom.ren, ren_ren]
      all_goals rfl

theorem Tpl.ren_run (r : Ren V W) (a : Fin n → Ty V) (t : Tpl V n) :
    (Tpl.run t a).ren r =
      Tpl.run (t.ren (Ren.slots r n)) (fun i => (a i).ren r) := by
  apply Ty.ren_ground
  intro m x
  cases x <;> rfl

theorem Ty.ren_sub (g : Sub V W) (h : Sub Z U)
    (r : Ren V Z) (s : Ren W U)
    (e : ∀⦃n⦄ (x : V n), (g x).ren (Ren.slots s n) = h (r x)) (A : Ty V) :
    (A.sub g).ren s = (A.ren r).sub h := by
  induction A generalizing W Z U with
  | app x a ih => simp only [sub, ren, Tpl.ren_run, e, fun i => ih i g h r s e]
  | arr A B ih jh => simp only [sub, ren, ih g h r s e, jh g h r s e]
  | all k A ih =>
    simp only [sub, ren]
    congr 1
    apply ih
    intro n x
    cases x with
    | top => exact Tpl.atom_ren _ _
    | old x =>
      simp only [Sub.lift, Ren.lift, ← e, ren_ren]
      congr 1
      funext i y
      cases y <;> rfl

def Sub.identity : Sub V V := fun ⦃_⦄ x => Tpl.atom x

theorem Sub.lift_id (k : Nat) : Sub.lift (V := V) Sub.identity k = Sub.identity := by
  funext i x
  cases x with
  | top => rfl
  | old x => exact Tpl.atom_ren _ _

@[simp] theorem Ty.sub_id (A : Ty V) : A.sub Sub.identity = A := by
  induction A with
  | app x a ih => simp only [sub, Sub.identity, Tpl.atom_run, ih]
  | arr A B ih jh => simp only [sub, ih, jh]
  | all k A ih => simp only [sub, Sub.lift_id, ih]

theorem Ty.sub_wk (s : Sub V W) (A : Ty V) :
    (A.ren (Ren.wk (k := k))).sub (Sub.lift s k) = (A.sub s).ren Ren.wk := by
  symm
  exact Ty.ren_sub _ _ _ _ (by intros; rfl) _

end FomegaCollapse
