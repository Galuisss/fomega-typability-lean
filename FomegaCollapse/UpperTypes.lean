import FomegaCollapse.UpperOps

/-! The types of the normal witness. The boolean index distinguishes the
input table (`true`) from the output table (`false`). -/

namespace FomegaCollapse.Upper
variable {V W : World} {n k m : Nat}

def atom0 (x : V 0) : Ty V := .app x Fin.elim0

def bot (V : World) : Ty V := .all 0 (atom0 .top)

def consume (A : Ty V) : Ty V :=
  .all 0 (.arr (atom0 .top) (A.ren Ren.wk))

def cont (V : World) := consume (consume (consume (bot V)))
def out (V : World) : Ty V := .arr (cont V) (bot V)

/-- The instance used to type K. -/
def inc (V : World) : Tpl V 1 := .arr (bot _) (proj 0)

def law (p : Tpl V 1) : Ty V := .all 0
  (.arr (atom0 .top) (call (ren Ren.wk p) (atom0 .top)))

def tick (q : Tpl (Next V 1) 1) : Ty V :=
  .all 1 (.arr (law (Tpl.atom .top)) (law q))

def twice (V : World) := tick (V := V) (sq (Tpl.atom .top))

def op (b : Bool) (g : Tpl V n) (r : Row V) (p : Tpl V 1) : Tpl V 1 :=
  if b then upper g r p else lower g r p

def step (b : Bool) (g : Tpl V n) (r : Row V) : Ty V :=
  tick (op b (ren Ren.wk g) (renRow Ren.wk r) (Tpl.atom .top))

def doubled (g : Tpl V n) (r : Row V) : Ty V :=
  let a := ren (k := n) (Ren.wk (k := 1)) g
  let v := renRow (Ren.wk (k := 1)) r
  tick (lower a v (lower a v (Tpl.atom .top)))

/-- Introduce the binary selectors one at a time, last selector first. -/
def pack : {V : World} → Nat → Bool → Tpl V n → Row V → Ty V
  | V, 0, b, g, r => .arr (step b g r) (out V)
  | _, m+1, b, g, r =>
    .all 2 (pack m b (ren Ren.wk g) (add (Tpl.atom .top) (renRow Ren.wk r)))

def side (b : Bool) (g : Tpl V n) : Ty V := pack n b g nilRow

def witnessTy (V : World) (n : Nat) : Ty V :=
  .all n (.arr (side true (Tpl.atom .top)) (side false (Tpl.atom .top)))

@[simp] theorem sub_bot (s : Sub V W) : (bot V).sub s = bot W := by
  simp only [bot, atom0, Ty.sub, Sub.lift, Tpl.atom_run]
  congr 2
  funext i
  exact Fin.elim0 i

@[simp] theorem sub_consume (s : Sub V W) (A : Ty V) :
    (consume A).sub s = consume (A.sub s) := by
  simp only [consume, Ty.sub, ← Ty.sub_wk]
  congr 2
  simp only [atom0, Ty.sub, Sub.lift, Tpl.atom_run]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp] theorem sub_cont (s : Sub V W) : (cont V).sub s = cont W := by simp [cont]
@[simp] theorem sub_out (s : Sub V W) : (out V).sub s = out W := by simp [out, Ty.sub]

@[simp] theorem ren_bot (r : Ren V W) : (bot V).ren r = bot W := by
  rw [ren_as_sub, sub_bot]

@[simp] theorem ren_inc (r : Ren V W) : ren r (inc V) = inc W := by
  unfold inc ren
  rw [Ty.ren, ren_bot, show (proj (V := V) 0).ren (Ren.slots r 1) = _ from ren_proj r 0]

@[simp] theorem sub_call (s : Sub V W) (p : Tpl V 1) (A : Ty V) :
    (call p A).sub s = call (sub s p) (A.sub s) := Tpl.sub_run ..

@[simp] theorem sub_law (s : Sub V W) (p : Tpl V 1) :
    (law p).sub s = law (sub s p) := by
  have e : (atom0 (V := Next V 0) .top).sub (Sub.lift s 0) = atom0 .top := by
    simp only [atom0, Ty.sub, Sub.lift, Tpl.atom_run]
    congr 1
    funext i
    exact Fin.elim0 i
  simp only [law, Ty.sub, e, sub_call, sub_wk]

@[simp] theorem ren_law (r : Ren V W) (p : Tpl V 1) :
    (law p).ren r = law (ren r p) := by rw [ren_as_sub, sub_law, sub_ren]

@[simp] theorem sub_tick (s : Sub V W) (q : Tpl (Next V 1) 1) :
    (tick q).sub s = tick (sub (Sub.lift s 1) q) := by
  simp only [tick, Ty.sub, sub_law, sub_atom]
  rfl

@[simp] theorem sub_op (s : Sub V W) (b : Bool) (g : Tpl V n) (r : Row V)
    (p : Tpl V 1) : sub s (op b g r p) = op b (sub s g) (subRow s r) (sub s p) := by
  cases b <;> simp [op]

@[simp] theorem sub_step (s : Sub V W) (b : Bool) (g : Tpl V n) (r : Row V) :
    (step b g r).sub s = step b (sub s g) (subRow s r) := by
  simp only [step, sub_tick, sub_op, sub_wk, subRow_wk, sub_atom]
  rfl

@[simp] theorem ren_step (s : Ren V W) (b : Bool) (g : Tpl V n) (r : Row V) :
    (step b g r).ren s = step b (ren s g) (renRow s r) := by
  rw [ren_as_sub, sub_step, sub_ren, subRow_ren]

@[simp] theorem sub_pack (s : Sub V W) (m : Nat) (b : Bool) (g : Tpl V n) (r : Row V) :
    (pack m b g r).sub s = pack m b (sub s g) (subRow s r) := by
  induction m generalizing V W with
  | zero => simp only [pack, Ty.sub, sub_step, sub_out]
  | succ m ih =>
    simp only [pack, Ty.sub, ih, sub_wk, subRow_add, subRow_wk, sub_atom]
    rfl

@[simp] theorem ren_pack (s : Ren V W) (m : Nat) (b : Bool) (g : Tpl V n) (r : Row V) :
    (pack m b g r).ren s = pack m b (ren s g) (renRow s r) := by
  rw [ren_as_sub, sub_pack, sub_ren, subRow_ren]

@[simp] theorem ren_side (s : Ren V W) (b : Bool) (g : Tpl V n) :
    (side b g).ren s = side b (ren s g) := by simp [side]

@[simp] theorem sub_side (s : Sub V W) (b : Bool) (g : Tpl V n) :
    (side b g).sub s = side b (sub s g) := by simp [side]

theorem proj_step {i j : Fin n} (e : i.val+1 = j.val) (r : Row V) :
    step true (proj i) r = step false (proj j) r := by
  simp only [step, op, ↓reduceIte, Bool.false_eq_true, ren_proj, upper_proj, lower_proj, e]

theorem proj_pack {i j : Fin n} (e : i.val+1 = j.val) (r : Row V) :
    pack m true (proj i) r = pack m false (proj j) r := by
  induction m generalizing V with
  | zero => rw [pack, pack, proj_step e]
  | succ m ih => simp only [pack, ren_proj, ih]

theorem proj_side {i j : Fin n} (e : i.val+1 = j.val) :
    side true (proj (V := V) i) = side false (proj j) :=
  proj_pack e _

/-- Only positions strictly below n−1 can affect a lower-table entry. -/
theorem high_left (g : Tpl V n) (r : Row V) (e : r 0 = proj 0) :
    step true g r = twice V := by
  simp only [step, op, ↓reduceIte, upper, renRow, e, ren_proj, alt_zero, twice]

theorem high_right (g : Tpl V n) (r q : Row V) (e : r 0 = proj 1)
    (hr : ∀ j, j+1 < n → r (j+1) = q j) : step true g r = doubled g q := by
  have h (j : Nat) (hj : j+1 < n) :
      shift (renRow (Ren.wk (k := 1)) r) j = renRow Ren.wk q j :=
    congrArg (ren Ren.wk) (hr j hj)
  simp only [step, op, ↓reduceIte, upper, renRow, e, ren_proj, alt_one, doubled]
  rw [lower_congr h, lower_congr h]

theorem law_apply (p : Tpl V 1) (A : Ty V) :
    (Ty.arr (atom0 .top) (call (ren Ren.wk p) (atom0 .top))).sub
      (Sub.openAt (A.ren Ren.base)) = .arr A (call p A) := by
  have e : (atom0 (V := Next V 0) .top).sub (Sub.openAt (A.ren Ren.base)) = A := by
    simp only [atom0, Ty.sub, Sub.openAt, Tpl.run, Ty.ground_after_ren]
    exact Ty.ground_id _
  rw [Ty.sub, e, sub_call, e, open_wk]

theorem step_apply (g : Tpl V n) (r : Row V) (p : Tpl V 1) :
    (Ty.arr (law (Tpl.atom .top))
      (law (op false (ren Ren.wk g) (renRow Ren.wk r) (Tpl.atom .top)))).sub
      (Sub.openAt p) = .arr (law p) (law (lower g r p)) := by
  simp only [Ty.sub, sub_law, sub_op, sub_atom, open_wk, openRow_wk]
  rfl

end FomegaCollapse.Upper
