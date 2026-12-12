import FomegaCollapse.TwoRigidRules

/-! In a projection-only derivation, the type of a neutral term depends
only on the declaration of its head. This fixes the result of every use
of the composite d x when d is realized by the Church numeral two. -/

namespace FomegaCollapse.TwoRigid
open Target

variable {V W : World} {Γ Δ : Ctx V} {x : Tm} {i k : Nat} {A B C T : Ty V}

private theorem ren_as_sub (a : Ty V) (r : Ren V W) :
    a.ren r = a.sub (fun ⦃_⦄ x => Tpl.atom (r x)) := by
  have e := Ty.ren_sub Sub.identity (fun ⦃_⦄ y => Tpl.atom (r y))
    (fun ⦃_⦄ x => x) r (by intro _ x; exact Tpl.atom_ren _ _) a
  simpa only [Ty.sub_id, Ty.ren_id] using e

/-- Any two substitutions agreeing on T agree on B. -/
def Controls (T B : Ty V) : Prop :=
  ∀ ⦃W : World⦄ (s t : Sub V W), T.sub s = T.sub t → B.sub s = B.sub t

theorem Controls.trans (h : Controls T A) (g : Controls A B) : Controls T B :=
  fun _ s t e => g s t (h s t e)

theorem Controls.dom (h : Controls T (.arr A B)) : Controls T A := by
  intro W s t e
  exact (Ty.arr.inj (h s t e)).1

theorem Controls.cod (h : Controls T (.arr A B)) : Controls T B := by
  intro W s t e
  exact (Ty.arr.inj (h s t e)).2

theorem Controls.gen {a : Ty (Next V k)}
    (h : Controls (T.ren Ren.wk) a) : Controls T (.all k a) := by
  intro W s t e
  rw [Ty.sub, Ty.sub, h _ (t.lift k) (by rw [Ty.sub_wk, Ty.sub_wk, e])]

theorem Controls.inst {a : Ty (Next V 2)}
    (h : Controls T (.all 2 a)) (b : Bool) :
    Controls T (a.sub (Sub.openAt (Proj.prj b))) := by
  intro W s t e
  have h' := h s t e
  rw [Ty.sub, Ty.sub] at h'
  have eq : a.sub (s.lift 2) = a.sub (t.lift 2) := eq_of_heq (Ty.all.inj h').2
  rw [Ty.sub_open, Ty.sub_open t, eq, Proj.prj_sub, Proj.prj_sub]

theorem Controls.descend {a : Ty (Next V 2)} (h : Controls (T.ren Ren.wk) a) :
    ∃ U : Ty V, Controls T U ∧ U.ren Ren.wk = a := by
  let p := Proj.prj (V := V) false
  refine ⟨a.sub (Sub.openAt p), h.gen.inst false, ?_⟩
  rw [ren_as_sub, Ty.sub_sub]
  refine (h _ Sub.identity ?_).trans a.sub_id
  rw [← Ty.sub_sub, Ty.open_wk, ← ren_as_sub, Ty.sub_id]

theorem control_var (h : Proj Γ (.var i) A) (e : Γ[i]? = some T) : Controls T A := by
  generalize eq : Tm.var i = t at h
  induction h with
  | var j => cases eq; rw [e] at j; cases j; exact fun _ _ _ h => h
  | ap | lam => contradiction
  | gen _ ih => exact (ih (by simp [Ctx.wk, List.getElem?_map,e]) eq).gen
  | inst b _ ih => exact (ih e eq).inst b

theorem control_ap (h : Proj Γ (.ap (.var i) x) A) (e : Γ[i]? = some T) :
    Controls T A := by
  generalize eq : Tm.ap (.var i) x = t at h
  induction h with
  | var | lam => contradiction
  | ap hf _ _ _ => cases eq; exact (control_var hf e).cod
  | gen _ ih => exact (ih (by simp [Ctx.wk, List.getElem?_map,e]) eq).gen
  | inst b _ ih => exact (ih e eq).inst b

/-- A has the form ∀⃗r.U → C, with C independent of the prefix. -/
def Tail : {V : World} → Ty V → Ty V → Prop
  | _, _, .app .. => False
  | _, C, .arr _ B => B = C
  | _, C, .all _ A => Tail (C.ren Ren.wk) A

theorem Tail.sub (h : Tail C A) (s : Sub V W) : Tail (C.sub s) (A.sub s) := by
  induction A generalizing W with
  | app => contradiction
  | arr =>
    rw [Tail] at h
    rw [Ty.sub, Tail, h]
  | all k a ih =>
    rw [Ty.sub, Tail, ← Ty.sub_wk]
    exact ih h _

theorem Tail.ren (h : Tail C A) (r : Ren V W) : Tail (C.ren r) (A.ren r) := by
  rw [ren_as_sub, ren_as_sub A]
  exact h.sub _

theorem Tail.inst {a : Ty (Next V k)} (h : Tail C (.all k a)) (s : Tpl V k) :
    Tail C (a.sub (Sub.openAt s)) := by
  rw [Tail] at h
  have aux := h.sub (Sub.openAt s)
  rwa [Ty.open_wk] at aux

theorem Tail.var (h : Tail C T) (e : Γ[i]? = some T) (hv : Has Γ (.var i) A) :
    Tail C A := by
  generalize eq : Tm.var i = t at hv
  induction hv with
  | var j => cases eq; rw [e] at j; cases j; exact h
  | lam | ap => contradiction
  | gen _ ih => exact ih (h.ren Ren.wk) (by simp [Ctx.wk, List.getElem?_map,e]) eq
  | inst s _ ih => exact (ih h e eq).inst s

private def Fixed (T A : Ty V) := ∃ C, Controls T C ∧ Tail C A

private theorem Fixed.gen {a : Ty (Next V 2)} (h : Fixed (T.ren Ren.wk) a) :
    Fixed T (.all 2 a) := by
  obtain ⟨_,hc,ht⟩ := h
  obtain ⟨U,hu,rfl⟩ := hc.descend
  exact ⟨_,hu,ht⟩

private theorem Fixed.inst {a : Ty (Next V 2)} (h : Fixed T (.all 2 a)) (b : Bool) :
    Fixed T (a.sub (Sub.openAt (Proj.prj b))) := by
  obtain ⟨_,hc,ht⟩ := h
  exact ⟨_,hc,ht.inst _⟩

private theorem fixed_lam (h : Proj Γ (.lam (.ap (.var (i+1)) x)) A)
    (e : Γ[i]? = some T) : Fixed T A := by
  generalize eq : Tm.lam (.ap (.var (i+1)) x) = t at h
  induction h with
  | var | ap => contradiction
  | lam _ hb _ =>
    cases eq
    exact ⟨_, control_ap hb e, rfl⟩
  | gen _ ih => exact (ih (by simp [Ctx.wk, List.getElem?_map,e]) eq).gen
  | inst b _ ih => exact (ih e eq).inst b

theorem fixed_result (h : Proj Γ (.ap (.var i) x) A) (e : Γ[i]? = some T)
    (hd : Proj Δ Tm.D T) : ∃ C, Controls T C ∧ Tail C A := by
  change Fixed T A
  generalize eq : Tm.ap (.var i) x = t at h
  induction h with
  | var | lam => contradiction
  | ap hf _ _ _ =>
    cases eq
    obtain ⟨C,hc,ht⟩ := fixed_lam (hf.replace_var e hd).inv_lam (i := 0) rfl
    exact ⟨C,(control_var hf e).dom.trans hc,ht⟩
  | gen _ ih => exact (ih (by simp [Ctx.wk, List.getElem?_map,e]) (hd.wk 2) eq).gen
  | inst b _ ih => exact (ih e hd eq).inst b

end FomegaCollapse.TwoRigid
