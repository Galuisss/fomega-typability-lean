import FomegaCollapse.Plug
import FomegaCollapse.Height

namespace FomegaCollapse
variable {V W Z U : World} {n k : Nat}

def Ground.identity : Ground V V := fun ⦃_⦄ x => .var x

@[simp] theorem Ty.ground_id (A : Ty V) : A.ground Ground.identity = A := by
  induction A with
  | app x a ih => simp only [ground, Ground.identity, Atom.run, ih]
  | arr A B ih jh => simp only [ground, ih, jh]
  | @all V k A ih =>
    have e : Ground.lift (V := V) Ground.identity k = Ground.identity := by
      funext n x
      cases x <;> rfl
    simp only [ground, e, ih]

theorem Ty.ground_hole_id (A : Ty V) {g : Ground V V}
    (hg : ∀⦃i⦄ (x : V i) (a : Fin i → Ty V), (g x).run a = Ty.app x a) :
    A.ground g = A := by
  induction A with
  | app x a ih =>
    simp only [ground, hg, fun i => ih i hg]
  | arr A B ih jh => simp only [ground, ih hg, jh hg]
  | all k A ih =>
    simp only [ground]
    congr 1
    apply ih
    intro n x a
    cases x with
    | top => rfl
    | old x =>
      simp only [Ground.lift]
      specialize hg x
      generalize g x = w at *
      cases w with
      | var y =>
        have h := hg (fun _ => Ty.all 0 (.app .top Fin.elim0))
        simp [Atom.run] at h
        simpa only [Atom.ren, Atom.run, Ren.wk] using congrArg
          (fun v => Ty.app (Next.old (k := k) v) a) h
      | val T =>
        have ht := hg Fin.elim0
        simp only [Atom.run] at ht
        subst T
        simp only [Atom.ren, ren, Atom.run, Ren.wk]
        congr 1
        funext i
        exact Fin.elim0 i

@[simp] theorem Tpl.atom_sub (s : Sub V W) (x : V n) :
    (Tpl.atom x).sub (Sub.slots s n) = s x := by
  simp only [Tpl.atom, Ty.sub, Sub.slots, Tpl.run, Ty.ground_after_ren]
  apply Ty.ground_hole_id
  intro i y a
  cases y with
  | old => rfl
  | hole j =>
    simp only [Ren.slots, Ground.plug, Atom.run, Ty.ground]
    congr 1
    funext l
    exact Fin.elim0 l

def Sub.comp (g : Sub V W) (s : Sub W Z) : Sub V Z :=
  fun ⦃n⦄ x => (g x).sub (Sub.slots s n)

theorem Sub.lift_comp (g : Sub V W) (s : Sub W Z) (k : Nat) :
    Sub.comp (Sub.lift g k) (Sub.lift s k) = Sub.lift (Sub.comp g s) k := by
  funext n x
  cases x with
  | top => exact Tpl.atom_sub (Sub.lift s k) Next.top
  | old x =>
    simp only [Sub.comp, Sub.lift]
    symm
    apply Ty.ren_sub
    intro i y
    cases y with
    | old y =>
      simp only [Sub.slots, Ren.slots, Ren.wk, Sub.lift, Ty.ren_ren]
      congr 1
      funext n z
      cases z <;> rfl
    | hole j => exact Tpl.atom_ren _ _

theorem Ty.sub_sub (g : Sub V W) (s : Sub W Z) (A : Ty V) :
    (A.sub g).sub s = A.sub (Sub.comp g s) := by
  induction A generalizing W Z with
  | app x a ih => simp only [sub, Tpl.sub_run, ih, Sub.comp]
  | arr A B ih jh => simp only [sub, ih, jh]
  | all k A ih => simp only [sub, ih, Sub.lift_comp]

theorem Ty.sub_open (s : Sub V W) (t : Tpl V k) (A : Ty (Next V k)) :
    (A.sub (Sub.openAt t)).sub s =
      (A.sub (Sub.lift s k)).sub (Sub.openAt (t.sub (Sub.slots s k))) := by
  rw [sub_sub, sub_sub]
  congr 1
  funext n x
  cases x with
  | top => exact (Tpl.atom_sub (Sub.openAt (t.sub (Sub.slots s k))) Next.top).symm
  | old x =>
    simp only [Sub.comp, Sub.openAt, Sub.lift, Tpl.atom_sub]
    conv => lhs; rw [← Ty.sub_id (s x), ← Ty.ren_id ((s x).sub _)]
    apply Ty.ren_sub
    intro i y
    cases y with
    | old y =>
      simp only [Sub.identity, Ren.slots, Ren.wk, Sub.slots, Sub.openAt]
      rw [Tpl.atom_ren, Tpl.atom_ren]
      rfl
    | hole j =>
      simp only [Sub.identity, Ren.slots, Sub.slots]
      exact Tpl.atom_ren _ _

theorem Sub.Bd.slots {s : Sub V W} {b : Nat} (h : Sub.Bd s b) (k : Nat) :
    Sub.Bd (Sub.slots s k) b := by
  refine ⟨h.1, ?_⟩
  intro n x
  cases x with
  | old x => simpa only [Sub.slots, Ty.ht_ren] using h.2 x
  | hole => exact Nat.le_trans (Tpl.ht_atom _) h.1

def Sub.Finite (s : Sub V W) : Prop := ∃ b, Sub.Bd s b

theorem Sub.Finite.comp {g : Sub V W} {s : Sub W Z}
    (hg : Sub.Finite g) (hs : Sub.Finite s) : Sub.Finite (Sub.comp g s) := by
  obtain ⟨b,hb⟩ := hg
  obtain ⟨c,hc⟩ := hs
  refine ⟨b*c, Nat.le_trans hb.1 (Nat.le_mul_of_pos_right b (by have := hc.1; omega)), ?_⟩
  intro i x
  exact Nat.le_trans (Ty.ht_sub (hc.slots i) (g x)) (Nat.mul_le_mul_right c (hb.2 x))

theorem Sub.finite_open (t : Tpl V k) : Sub.Finite (Sub.openAt t) := by
  refine ⟨max 2 t.ht, Nat.le_max_left .., ?_⟩
  intro n x
  cases x with
  | top => exact Nat.le_max_right ..
  | old x => exact Nat.le_trans (Tpl.ht_atom x) (Nat.le_max_left ..)

end FomegaCollapse
