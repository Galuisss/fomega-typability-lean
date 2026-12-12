import FomegaCollapse.UpperTypes

/-! Height estimates for the finite table. One more row squares the previous
height bound, up to the constant depth of a binary selector. -/

namespace FomegaCollapse.Upper

def power (n : Nat) : Nat := 2 ^ (2 ^ (n+1)) - 1

theorem power_succ (n : Nat) : power (n+1) = power n * power n + 2 * power n := by
  have e (k : Nat) : power k + 1 = 2 ^ (2 ^ (k+1)) := by
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have h : power (n+1) + 1 = (power n + 1) * (power n + 1) := by
    rw [e, e, Nat.pow_succ 2 (n+1), Nat.pow_mul, Nat.pow_two]
  rw [Nat.succ_mul, Nat.mul_succ] at h
  omega

theorem power_pos (n : Nat) : n + 3 ≤ power n := by
  induction n with
  | zero => decide
  | succ n ih => rw [power_succ]; omega

theorem power_sq (n : Nat) : power n * power n + 6 ≤ power (n+1) := by
  rw [power_succ]
  have := power_pos n
  omega

theorem power_mono {i n : Nat} (h : i ≤ n) : power i ≤ power n := by
  exact Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h))) 1

def scale (n : Nat) := power (n+1)
def cap (n : Nat) := 16 * scale n

theorem scale_pos (n : Nat) : n + 15 ≤ scale n := by
  unfold scale
  induction n with
  | zero => decide
  | succ n ih => rw [power_succ (n+1)]; omega

theorem cap_ge (n : Nat) : 8 * scale n + n + 80 ≤ cap n := by
  have := scale_pos n
  unfold cap
  omega

variable {V W : World} {n i k : Nat} {r : Row V} {g : Tpl V n}

def Small (r : Row V) := ∀ i, (r i).ht ≤ 2

@[simp] theorem ht_ren (s : Ren V W) (p : Tpl V k) : (ren s p).ht = p.ht := Ty.ht_ren ..

theorem Small.ren (hr : Small r) (s : Ren V W) : Small (renRow s r) := by
  intro i
  simpa only [renRow, ht_ren] using hr i

theorem Small.add (hr : Small r) {t : Tpl V 2} (ht : t.ht ≤ 2) :
    Small (Upper.add t r) := by
  intro i
  cases i with
  | zero => exact ht
  | succ i => exact hr i

theorem Small.shift (hr : Small r) : Small (Upper.shift r) := fun i => hr (i+1)

theorem ht_proj_le (i : Fin k) : (proj (V := V) i).ht ≤ 2 := Nat.le_succ 1

theorem small_nil (V : World) : Small (nilRow (V := V)) :=
  fun _ => ht_proj_le 0

theorem ht_choose {f : Fin k → Tpl V 1} (t : Tpl V k) {d : Nat}
    (h : ∀ i, (f i).ht ≤ d) : (choose t f).ht ≤ d + t.ht := by
  simpa only [ht_ren, choose] using (Tpl.ht_run (ren (Ren.base (n := 1)) t) f h)

theorem ht_sq (p : Tpl V 1) : (sq p).ht ≤ 2 * p.ht := by
  have hh : (sq p).ht ≤ p.ht + p.ht := ht_choose p (fun _ => Nat.le_refl _)
  omega

theorem ht_alt {t : Tpl V 2} (ht : t.ht ≤ 2) (a b : Tpl V 1) :
    (alt t a b).ht ≤ max a.ht b.ht + 2 := by
  apply Nat.le_trans (ht_choose (d := max a.ht b.ht) t _) (Nat.add_le_add_left ht _)
  intro i
  split <;> omega

private theorem fit (n : Nat) (p : Tpl V 1) {z : Nat}
    (h : z ≤ max (2 * p.ht) (power n * (power n * p.ht)) + 2) :
    z ≤ power (n+1) * p.ht := by
  have hp := p.ht_pos
  have hsq := Nat.mul_le_mul_right p.ht (power_sq n)
  rw [Nat.add_mul, Nat.mul_assoc] at hsq
  have hn := Nat.mul_le_mul_right p.ht (power_pos (n+1))
  rw [Nat.add_mul] at hn
  omega

theorem ht_level (hr : Small r) (i : Nat) (p : Tpl V 1) :
    (level r i p).ht ≤ power i * p.ht := by
  induction i generalizing r p with
  | zero =>
    exact Nat.le_trans (ht_sq p)
      (Nat.mul_le_mul_right p.ht (show 2 ≤ power 0 by decide))
  | succ i ih =>
    rw [level]
    apply fit
    refine Nat.le_trans (ht_alt (hr 0) _ _) ?_
    have ha := ht_sq p
    have hb := Nat.le_trans (ih hr.shift (level _ i p)) (Nat.mul_le_mul_left _ (ih hr.shift p))
    omega

theorem ht_lower (hg : g.ht ≤ 2) (hr : Small r) (p : Tpl V 1) :
    (lower g r p).ht ≤ power n * p.ht := by
  have hp := p.ht_pos
  have he := Nat.mul_le_mul_right p.ht (power_pos n)
  rw [Nat.add_mul] at he
  apply Nat.le_trans (ht_choose (d := power n * p.ht - 2) g _) (by omega)
  intro i
  have h := ht_level hr i.val p
  have hb := Nat.mul_le_mul_right p.ht <|
    Nat.le_trans (power_sq i.val) (power_mono i.isLt)
  have hi := Nat.mul_le_mul_right p.ht <|
    Nat.mul_le_mul_left (power i.val) (show 1 ≤ power i.val by have := power_pos i.val; omega)
  rw [Nat.add_mul] at hb
  rw [Nat.mul_one] at hi
  omega

theorem ht_double (hg : g.ht ≤ 2) (hr : Small r) (p : Tpl V 1) :
    (lower g r (lower g r p)).ht ≤ scale n * p.ht := by
  apply fit n p
  have h := Nat.le_trans (ht_lower hg hr (lower g r p)) (Nat.mul_le_mul_left _ (ht_lower hg hr p))
  omega

theorem ht_op (b : Bool) (hg : g.ht ≤ 2) (hr : Small r) (p : Tpl V 1) :
    (op b g r p).ht ≤ scale n * p.ht := by
  cases b with
  | false =>
    exact Nat.le_trans (ht_lower hg hr p)
      (Nat.mul_le_mul_right p.ht (power_mono (Nat.le_succ _)))
  | true =>
    apply fit n p
    have ha := ht_sq p
    have hb := Nat.le_trans (ht_lower hg hr.shift (lower g (shift r) p))
      (Nat.mul_le_mul_left _ (ht_lower hg hr.shift p))
    exact Nat.le_trans (ht_alt (hr 0) _ _) (by omega)

@[simp] theorem ht_bot (V : World) : (bot V).ht = 2 := rfl
@[simp] theorem ht_inc (V : World) : (inc V).ht = 3 := rfl
@[simp] theorem ht_cont (V : World) : (cont V).ht = 8 := rfl
@[simp] theorem ht_out (V : World) : (out V).ht = 9 := rfl
@[simp] theorem ht_atom0 (x : V 0) : (atom0 x).ht = 1 := rfl
@[simp] theorem ht_var (x : V 1) : (Tpl.atom x).ht = 2 := rfl

theorem ht_law (p : Tpl V 1) : (law p).ht ≤ p.ht + 3 := by
  have h : (call (ren (Ren.wk (k := 0)) p) (atom0 .top)).ht ≤ 1 + p.ht := by
    rw [← ht_ren (Ren.wk (k := 0)) p]
    exact Tpl.ht_run _ _ (fun _ => Nat.le_refl 1)
  simp only [law, Ty.ht, ht_atom0]
  omega

theorem ht_tick (q : Tpl (Next V 1) 1) : (tick q).ht ≤ q.ht + 9 := by
  have h₁ := ht_law (Tpl.atom (V := Next V 1) Next.top)
  have h₂ := ht_law q
  rw [ht_var] at h₁
  simp only [tick, Ty.ht]
  omega

theorem ht_step (b : Bool) (hg : g.ht ≤ 2) (hr : Small r) :
    (step b g r).ht ≤ 2 * scale n + 9 := by
  have h := ht_op b (g := ren (Ren.wk (k := 1)) g) (by simpa using hg)
    (hr.ren Ren.wk) (Tpl.atom .top)
  rw [ht_var] at h
  exact Nat.le_trans (ht_tick _) (by omega)

theorem ht_doubled (hg : g.ht ≤ 2) (hr : Small r) :
    (doubled g r).ht ≤ 2 * scale n + 9 := by
  have h := ht_double (g := ren (Ren.wk (k := 1)) g) (by simpa using hg)
    (hr.ren Ren.wk) (Tpl.atom .top)
  rw [ht_var] at h
  exact Nat.le_trans (ht_tick _) (by omega)

theorem ht_pack (m : Nat) (b : Bool) (hg : g.ht ≤ 2) (hr : Small r) :
    (pack m b g r).ht ≤ 2 * scale n + m + 10 := by
  induction m generalizing V with
  | zero =>
    rw [pack, Ty.ht, ht_out]
    have := ht_step b hg hr
    omega
  | succ m ih =>
    rw [pack, Ty.ht]
    have h := ih (g := ren (Ren.wk (k := 2)) g) (by simpa using hg)
      ((hr.ren Ren.wk).add (Tpl.ht_atom .top))
    omega

theorem ht_side (b : Bool) (hg : g.ht ≤ 2) :
    (side b g).ht ≤ 2 * scale n + n + 10 := ht_pack _ _ hg (small_nil _)

theorem ht_witnessTy (V : World) (n : Nat) :
    (witnessTy V n).ht ≤ 2 * scale n + n + 12 := by
  have h₀ := ht_side true (Tpl.ht_atom (V := Next V n) Next.top)
  have h₁ := ht_side false (Tpl.ht_atom (V := Next V n) Next.top)
  rw [witnessTy, Ty.ht, Ty.ht]
  omega

end FomegaCollapse.Upper
