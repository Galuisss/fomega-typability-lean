import FomegaCollapse.Types

namespace FomegaCollapse

variable {V W Z : World} {n k : Nat}

def fmax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (f 0) (fmax n (fun i => f i.succ))

theorem le_fmax (f : Fin n → Nat) (i : Fin n) : f i ≤ fmax n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [fmax]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih (fun i => f i.succ) j) (Nat.le_max_right _ _)

theorem fmax_le {f : Fin n → Nat} {b : Nat} (h : ∀i, f i ≤ b) : fmax n f ≤ b := by
  induction n with
  | zero => simp [fmax]
  | succ n ih =>
    rw [fmax]
    have ha := h 0
    have hb := ih (f := fun i => f i.succ) (fun i => h i.succ)
    omega

def Ty.ht : {V : World} → Ty V → Nat
  | _, .app (n := n) _ a => fmax n (fun i => (a i).ht) + 1
  | _, .arr A B => max A.ht B.ht + 1
  | _, .all _ A => A.ht + 1

theorem Ty.ht_pos (A : Ty V) : 1 ≤ A.ht := by cases A <;> simp [ht]

@[simp] theorem Ty.ht_ren (r : Ren V W) (A : Ty V) : (A.ren r).ht = A.ht := by
  induction A generalizing W with
  | app x a ih => simp only [ren, ht, ih]
  | arr A B ih jh => simp only [ren, ht, ih, jh]
  | all k A ih => simp only [ren, ht, ih]

def Atom.Bd (d : Nat) : Atom W n → Prop
  | .var _ => True
  | .val a => a.ht ≤ d

theorem Ty.ht_ground {d : Nat} {g : Ground V W}
    (hg : ∀⦃n⦄ (x : V n), (g x).Bd d) (A : Ty V) :
    (A.ground g).ht ≤ d + A.ht := by
  induction A generalizing W with
  | @app V n x a ih =>
    rw [ground, ht]
    have hb := hg x
    generalize g x = v at *
    cases v with
    | val B =>
      simp only [Atom.Bd] at hb
      simp only [Atom.run]
      omega
    | var y =>
      simp only [Atom.run, ht]
      rw [← Nat.add_assoc]
      apply Nat.succ_le_succ
      apply fmax_le
      intro i
      exact Nat.le_trans (ih i hg) (Nat.add_le_add_left (le_fmax (fun j => (a j).ht) i) d)
  | arr A B ih jh =>
    simp only [ground, ht]
    have ha := ih hg
    have hb := jh hg
    omega
  | all k A ih =>
    simp only [ground, ht]
    rw [← Nat.add_assoc]
    apply Nat.succ_le_succ
    apply ih
    intro n x
    cases x with
    | top => trivial
    | old x =>
      have hh := hg x
      simp only [Ground.lift]
      generalize g x = v at *
      cases v <;> simp only [Atom.ren, Atom.Bd, ht_ren] at * <;> assumption

theorem Tpl.ht_run (t : Tpl W n) (a : Fin n → Ty W) {d : Nat} (ha : ∀i, (a i).ht ≤ d) :
    (Tpl.run t a).ht ≤ d + t.ht := by
  apply Ty.ht_ground
  intro m x
  cases x with
  | old => trivial
  | hole i => exact ha i

def Sub.Bd (s : Sub V W) (b : Nat) : Prop :=
  2 ≤ b ∧ ∀⦃n⦄ (x : V n), (s x).ht ≤ b

theorem Tpl.ht_atom (x : V n) : (Tpl.atom x).ht ≤ 2 := by
  simp only [Tpl.atom, Ty.ht, fmax]
  exact Nat.succ_le_succ (fmax_le fun _ => Nat.le_refl 1)

theorem Sub.Bd.lift {s : Sub V W} {b : Nat} (h : Sub.Bd s b) (k : Nat) :
    Sub.Bd (Sub.lift s k) b := by
  refine ⟨h.1, ?_⟩
  intro n x
  cases x with
  | old x => simpa only [Sub.lift, Ty.ht_ren] using h.2 x
  | top => exact Nat.le_trans (Tpl.ht_atom _) h.1

theorem Ty.ht_sub {s : Sub V W} {b : Nat} (h : Sub.Bd s b) (A : Ty V) :
    (A.sub s).ht ≤ A.ht * b := by
  induction A generalizing W with
  | @app V n x a ih =>
    simp only [sub, ht, Nat.succ_mul]
    refine Nat.le_trans (Tpl.ht_run (s x) _ (d := fmax n (fun i => (a i).ht) * b) ?_) ?_
    · intro i
      exact Nat.le_trans (ih i h) (Nat.mul_le_mul_right b (le_fmax (fun j => (a j).ht) i))
    · exact Nat.add_le_add_left (h.2 x) _
  | arr A B ih jh =>
    simp only [sub, ht, Nat.succ_mul]
    have ha := Nat.le_trans (ih h) (Nat.mul_le_mul_right b (Nat.le_max_left A.ht B.ht))
    have hb := Nat.le_trans (jh h) (Nat.mul_le_mul_right b (Nat.le_max_right A.ht B.ht))
    have := h.1
    omega
  | all k A ih =>
    simp only [sub, ht, Nat.succ_mul]
    have ha := ih (h.lift k)
    have := h.1
    omega

end FomegaCollapse
