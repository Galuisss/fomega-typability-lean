import FomegaCollapse.UpperHeight
import FomegaCollapse.Bounded

/-! The local rules used by the witness. Every intermediate judgment has
the stated common bound, including the results of specialization. -/

namespace FomegaCollapse.Upper

variable {V : World} {Γ : Ctx V} {n m i k h : Nat} {f x : Tm}
    {r : Row V} {g : Tpl V n} {A B : Ty V}

private theorem inst {C : Ty (Next V k)} (z : Tpl V k) (ht : BHas h Γ f (.all k C))
    (e : C.sub (Sub.openAt z) = A) (ha : A.ht ≤ h) : BHas h Γ f A := by
  subst A
  exact .inst z ht ha

private theorem all_le {C : Ty (Next V k)} (ht : (Ty.all k C).ht ≤ h) : C.ht ≤ h := by
  rw [Ty.ht] at ht
  omega

theorem use_arg (hf : BHas h Γ f (consume B)) (hx : BHas h Γ x A)
    (hh : A.ht + 1 ≤ h) : BHas h Γ (.ap f x) B := by
  refine .ap (inst (A.ren Ren.base) hf ?_ ?_) hx
  · have e : (atom0 (V := Next V 0) .top).sub (Sub.openAt (A.ren Ren.base)) = A := by
      simp only [atom0, Ty.sub, Sub.openAt, Tpl.run, Ty.ground_after_ren]
      exact Ty.ground_id _
    rw [Ty.sub, e, Ty.open_wk]
  · have he := hf.ht
    simp only [consume, Ty.ht, Ty.ht_ren, ht_atom0] at he ⊢
    omega

theorem law_app {p : Tpl V 1} (hf : BHas h Γ f (law p))
    (hx : BHas h Γ x A) (hh : A.ht + p.ht + 1 ≤ h) :
    BHas h Γ (.ap f x) (call p A) := by
  refine .ap (inst (A.ren Ren.base) hf (law_apply p A) ?_) hx
  have hb : (call p A).ht ≤ A.ht + p.ht := Tpl.ht_run _ _ (fun _ => Nat.le_refl _)
  rw [Ty.ht]
  omega

@[simp] theorem ren_sq {W : World} (s : Ren V W) (p : Tpl V 1) :
    ren s (sq p) = sq (ren s p) := by rw [← sub_ren, sub_sq, sub_ren]

theorem square_law {p : Tpl V 1} (hp : p.ht ≤ 2) (hh : 20 ≤ h) (Γ : Ctx V) :
    BHas h (law p :: Γ) (Tm.square (.var 0)) (law (sq p)) := by
  have he : (law (sq p)).ht ≤ h := by
    have := ht_law (sq p)
    have := ht_sq p
    omega
  refine BHas.gen ?_ he
  refine BHas.lam ?_ (all_le he)
  let D := atom0 (V := Next V 0) .top
  let F := ren (Ren.wk (k := 0)) p
  let Ξ := D :: Ctx.wk (law p :: Γ) 0
  have hu : F.ht ≤ 2 := by simpa only [F, ht_ren] using hp
  have hf : BHas h Ξ (.var 1) (law F) := by
    apply BHas.var
    · simp only [Ξ, Ctx.wk, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        ren_law, F]
    · have := ht_law F
      omega
  have hx : BHas h Ξ (.var 0) D := BHas.var rfl (by rw [show D.ht = 1 from rfl]; omega)
  have ht : (call F D).ht ≤ 1 + F.ht := Tpl.ht_run _ _ (fun _ => Nat.le_refl 1)
  rw [ren_sq, call_sq]
  have hy := law_app (p := F) (A := D) hf hx (by rw [show D.ht = 1 from rfl]; omega)
  exact law_app (p := F) (A := call F D) hf hy (by omega)

theorem type_D (Γ : Ctx V) (hh : 20 ≤ h) : BHas h Γ Tm.D (twice V) := by
  have hb : (twice V).ht ≤ h := by
    have hq := ht_tick (V := V) (sq (Tpl.atom .top))
    have he := ht_sq (Tpl.atom (V := Next V 1) Next.top)
    rw [ht_var] at he
    unfold twice
    omega
  exact .gen (.lam (square_law (Nat.le_of_eq (ht_var _)) hh _) (all_le hb)) hb

theorem call_inc (A : Ty V) : call (inc V) A = .arr (bot V) A := by
  simp only [call, inc, proj, bot, atom0, Tpl.run, Ty.ground, Ground.lift, Ground.plug, Atom.run]
  congr 3
  funext i
  exact Fin.elim0 i

theorem type_K (Γ : Ctx V) (hh : 20 ≤ h) : BHas h Γ Tm.K (law (inc V)) := by
  have hb : (law (inc V)).ht ≤ h := by
    have := ht_law (inc V)
    rw [ht_inc] at this
    omega
  refine .gen ?_ hb
  refine .lam ?_ (all_le hb)
  rw [ren_inc, call_inc]
  apply BHas.lam
  · exact .var rfl (by rw [ht_atom0]; omega)
  · rw [Ty.ht, ht_bot, ht_atom0]; omega

theorem step_app (p : Tpl V 1) (hf : BHas h Γ f (step false g r))
    (hx : BHas h Γ x (law p)) (hh : p.ht + (lower g r p).ht + 4 ≤ h) :
    BHas h Γ (.ap f x) (law (lower g r p)) := by
  refine .ap (inst p hf (step_apply g r p) ?_) hx
  have := ht_law p
  have := ht_law (lower g r p)
  rw [Ty.ht]
  omega

theorem lower_le (hg : g.ht ≤ 2) (hr : Small r) (p : Tpl V 1) :
    (lower g r p).ht ≤ scale n * p.ht :=
  ht_op false hg hr p

theorem type_tail (hg : g.ht ≤ 2) (hr : Small r)
    (hf : BHas (cap n) Γ f (step false g r)) :
    BHas (cap n) Γ (.ap f Tm.K) (law (lower g r (inc V))) := by
  have := cap_ge n
  apply step_app _ hf (type_K _ (by omega))
  have h := lower_le hg hr (inc V)
  rw [ht_inc] at h ⊢
  omega

theorem type_square (hg : g.ht ≤ 2) (hr : Small r)
    (hf : Γ[i]? = some (step false g r)) :
    BHas (cap n) Γ (Tm.square (.var i)) (doubled g r) := by
  have hcap := cap_ge n
  have hh : (doubled g r).ht ≤ cap n := Nat.le_trans (ht_doubled hg hr) (by omega)
  refine .gen (.lam ?_ (all_le hh)) hh
  let p := Tpl.atom (V := Next V 1) Next.top
  let a := ren (Ren.wk (k := 1)) g
  let v := renRow (Ren.wk (k := 1)) r
  let Ξ := law p :: Ctx.wk Γ 1
  have ha : a.ht ≤ 2 := by simpa [a] using hg
  have hv : Small v := hr.ren Ren.wk
  have h₁ := lower_le ha hv p
  have h₂ := ht_double ha hv p
  have he : p.ht = 2 := rfl
  have hF : BHas (cap n) Ξ (.var (i+1)) (step false a v) := by
    apply BHas.var
    · simp [Ξ, Ctx.wk, List.getElem?_map, hf, a, v]
    · exact Nat.le_trans (ht_step _ ha hv) (by omega)
  have hX : BHas (cap n) Ξ (.var 0) (law p) :=
    .var rfl (Nat.le_trans (ht_law p) (by omega))
  rw [he] at h₁ h₂
  have hy := step_app (g := a) (r := v) p hF hX (by omega)
  exact step_app (g := a) (r := v) (lower a v p) hF hy (by omega)

end FomegaCollapse.Upper
