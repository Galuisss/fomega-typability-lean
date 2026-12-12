import FomegaCollapse.UpperRules

/-! The two uses of z select either the seed or two steps from f. -/

namespace FomegaCollapse.Upper
variable {V : World} {Γ : Ctx V} {n m : Nat} {g : Tpl V n}
  {r q : Row V} {z : Tm}

def splice (r q : Row V) (m : Nat) : Row V :=
  fun j => if j < m then r j else q (j-m)

@[simp] theorem splice_zero (r q : Row V) : splice r q 0 = q := by
  funext j
  simp [splice]

theorem splice_succ (r q : Row V) (m : Nat) :
    splice r q (m+1) = splice r (add (r m) q) m := by
  funext j
  by_cases h : j < m
  · simp only [splice, h, Nat.lt_succ_of_lt h, ↓reduceIte]
  by_cases e : j = m
  · subst j
    simp [splice, add]
  have he : j - m = (j - (m+1))+1 := by omega
  simp only [splice, h, show ¬j < m+1 by omega, he, add, ↓reduceIte]

private theorem open_pack (m : Nat) (g : Tpl V n) (r : Row V) (t : Tpl V 2) :
    (pack m true (ren (Ren.wk (k := 2)) g)
       (add (Tpl.atom .top) (renRow Ren.wk r))).sub (Sub.openAt t) =
      pack m true g (add t r) := by
  simp only [sub_pack, open_wk, subRow_add, sub_atom, openRow_wk]
  rfl

theorem open_rows (hg : g.ht ≤ 2) (hr : Small r) (hq : Small q) (hm : m ≤ n)
    (hz : BHas (cap n) Γ z (pack m true g q)) :
    BHas (cap n) Γ z (.arr (step true g (splice r q m)) (out V)) := by
  induction m generalizing q with
  | zero =>
    rw [splice_zero]
    exact hz
  | succ m ih =>
    rw [splice_succ]
    have hq' := hq.add (hr m)
    apply ih hq' (by omega)
    rw [pack] at hz
    have ht : (pack m true g (add (r m) q)).ht ≤ cap n :=
      Nat.le_trans (ht_pack m true hg hq') (by have := cap_ge n; omega)
    rw [← open_pack] at ht ⊢
    exact BHas.inst _ hz ht

theorem z_seed (hn : 0 < n) (hg : g.ht ≤ 2) (hz : BHas (cap n) Γ z (side true g)) :
    BHas (cap n) Γ z (.arr (twice V) (out V)) := by
  have h := open_rows hg (small_nil V) (small_nil V) (Nat.le_refl n) hz
  rw [high_left g _ (by simp [splice, hn, nilRow])] at h
  exact h

theorem z_double (hn : 0 < n) (hg : g.ht ≤ 2) (hr : Small r)
    (hz : BHas (cap n) Γ z (side true g)) :
    BHas (cap n) Γ z (.arr (doubled g r) (out V)) := by
  have hq := hr.add (ht_proj_le 1)
  have h := open_rows hg hq (small_nil V) (Nat.le_refl n) hz
  rw [high_right g _ r (by simp [splice, hn, add]) (by intro i hi; simp [splice, hi, add])] at h
  exact h

def body : Tm :=
  .lam (.lam (.ap (.ap (.ap (.var 0) (.ap (.var 2) Tm.D))
    (.ap (.var 2) (Tm.square (.var 1)))) (.ap (.var 1) Tm.K)))

theorem type_body (hn : 0 < n) (hg : g.ht ≤ 2) (hr : Small r)
    (hz : Γ[0]? = some (side true g)) :
    BHas (cap n) Γ body (.arr (step false g r) (out V)) := by
  let Ξ := cont V :: step false g r :: Γ
  have hh := cap_ge n
  have hZ : BHas (cap n) Ξ (.var 2) (side true g) :=
    .var hz (Nat.le_trans (ht_side true hg) (by omega))
  have hF : BHas (cap n) Ξ (.var 1) (step false g r) :=
    .var rfl (Nat.le_trans (ht_step false hg hr) (by omega))
  have hK : BHas (cap n) Ξ (.var 0) (cont V) :=
    .var rfl (by rw [ht_cont]; omega)
  have h₀ := BHas.ap (z_seed hn hg hZ) (type_D Ξ (by omega))
  have h₁ := BHas.ap (z_double hn hg hr hZ)
    (type_square (i := 1) hg hr (Γ := Ξ) rfl)
  have h₂ := type_tail hg hr hF
  have ho : (out V).ht + 1 ≤ cap n := by rw [ht_out]; omega
  have hl : (law (lower g r (inc V))).ht + 1 ≤ cap n := by
    have he := lower_le hg hr (inc V)
    rw [ht_inc] at he
    have := ht_law (lower g r (inc V))
    omega
  have h₃ := use_arg (use_arg (use_arg hK h₀ ho) h₁ ho) h₂ hl
  exact BHas.lam (BHas.lam h₃ (Nat.le_of_succ_le ho))
    (Nat.le_trans (ht_pack 0 false hg hr) (by omega))

theorem type_pack (hn : 0 < n) (hg : g.ht ≤ 2) (hr : Small r) (hm : m ≤ n)
    (hz : Γ[0]? = some (side true g)) :
    BHas (cap n) Γ body (pack m false g r) := by
  induction m generalizing V with
  | zero => exact type_body hn hg hr hz
  | succ m ih =>
    have he := Nat.le_trans (ht_pack (m+1) false hg hr)
      (show 2*scale n+(m+1)+10 ≤ cap n by have := cap_ge n; omega)
    apply BHas.gen _ he
    apply ih (g := ren (Ren.wk (k := 2)) g) (by simpa using hg)
      ((hr.ren Ren.wk).add (Tpl.ht_atom .top)) (by omega)
    simp [Ctx.wk, List.getElem?_map, hz]

theorem type_witness (V : World) (hn : 0 < n) :
    BHas (cap n) (V := V) [] (Tm.witness 1) (witnessTy V n) := by
  have h₀ := ht_witnessTy V n
  have hh := cap_ge n
  have h₁ : (witnessTy V n).ht ≤ cap n := by omega
  have h₂ : (Ty.arr (side true (Tpl.atom (V := Next V n) Next.top))
      (side false (Tpl.atom .top))).ht ≤ cap n := by
    rw [witnessTy, Ty.ht] at h₁
    omega
  apply BHas.gen _ h₁
  apply BHas.lam _ h₂
  exact type_pack hn (Tpl.ht_atom _) (small_nil _) (Nat.le_refl n) rfl

end FomegaCollapse.Upper
