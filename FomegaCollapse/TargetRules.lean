import FomegaCollapse.TargetBinary

namespace FomegaCollapse.Target

/-- The restricted first-order rules only quantify over binary constructors,
and can instantiate them only by a binary variable or either projection. -/
inductive Mini : {V : World} → Ctx V → Tm → Ty V → Prop where
  | var {V : World} {Γ : Ctx V} {i A} (h : Γ[i]? = some A) : Mini Γ (.var i) A
  | ap {V : World} {Γ : Ctx V} {f x A B} :
      Mini Γ f (.arr A B) → Mini Γ x A → Mini Γ (.ap f x) B
  | lam {V : World} {Γ : Ctx V} {t A B} :
      Binary A → Mini (A::Γ) t B → Mini Γ (.lam t) (.arr A B)
  | gen {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} :
      Mini (Ctx.wk Γ 2) t A → Mini Γ t (.all 2 A)
  | inst {V : World} {Γ : Ctx V} {t} {A : Ty (Next V 2)} (x : Pick V) :
      Mini Γ t (.all 2 A) → Mini Γ t (A.sub (Sub.openAt (Pick.tpl x)))

variable {V W : World} {Γ Δ : Ctx V} {t : Tm} {A : Ty V}

theorem Mini.has (h : Mini Γ t A) : Has Γ t A := by
  induction h with
  | var h => exact .var h
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ _ ih => exact .lam ih
  | gen _ ih => exact .gen ih
  | inst x _ ih => exact .inst (Pick.tpl x) ih

theorem Mini.ren (ht : Mini Γ t A) (r : Ren V W) :
    Mini (Γ.map (Ty.ren r)) t (A.ren r) := by
  induction ht generalizing W with
  | var h => exact .var (by simp [List.getElem?_map, h])
  | ap _ _ ih jh => exact .ap (ih r) (jh r)
  | lam ha _ ih => exact .lam (ha.ren r) (ih r)
  | gen _ ih =>
    apply Mini.gen
    simpa only [Ctx.wk, List.map_map, Function.comp_def, Ty.ren_ren, Ren.wk, Ren.lift] using
      ih (Ren.lift r 2)
  | inst x _ ih =>
    have e : ∀ ⦃i⦄ (y : Next _ 2 i), Ty.ren (Ren.slots r i) (Sub.openAt (Pick.tpl x) y)
        = Sub.openAt (Pick.tpl (Pick.ren r x)) (Ren.lift r 2 y) := by
      intro i y
      cases y with
      | old a => exact Tpl.atom_ren _ _
      | top => exact Pick.tpl_ren _ _
    rw [Ty.ren_sub _ _ _ _ e]
    exact Mini.inst (Pick.ren r x) (ih r)

theorem Mini.rename (ht : Mini Γ t A) (r : Nat → Nat)
    (hr : ∀ i T, Γ[i]? = some T → Δ[r i]? = some T) :
    Mini Δ (t.ren r) A := by
  induction ht generalizing r with
  | var h => exact Mini.var (hr _ _ h)
  | ap _ _ ih jh => exact .ap (ih r hr) (jh r hr)
  | lam ha _ ih =>
    apply Mini.lam ha
    apply ih (Tm.up r)
    intro i T hi
    cases i with
    | zero => exact hi
    | succ i => exact hr i T hi
  | gen _ ih =>
    apply Mini.gen
    apply ih r
    intro i T hi
    simp only [Ctx.wk, List.getElem?_map, Option.map_eq_some_iff] at *
    obtain ⟨U, hu, rfl⟩ := hi
    exact ⟨U, hr _ _ hu, rfl⟩
  | inst C _ ih => exact .inst C (ih r hr)

theorem Mini.mono (ht : Mini Γ t A)
    (e : ∀ i T, Γ[i]? = some T → Mini Δ (.var i) T) : Mini Δ t A := by
  induction ht with
  | var h => exact e _ _ h
  | ap _ _ ih jh => exact .ap (ih e) (jh e)
  | lam ha _ ih =>
    apply Mini.lam ha
    apply ih
    intro i T hi
    cases i with
    | zero => exact Mini.var hi
    | succ i => exact (e i T hi).rename Nat.succ (by intros; assumption)
  | gen _ ih =>
    apply Mini.gen
    apply ih
    intro i T hi
    simp only [Ctx.wk, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨U, hu, rfl⟩ := hi
    exact (e _ _ hu).ren Ren.wk
  | inst x _ ih => exact .inst x (ih e)

def BinaryCtx (Γ : Ctx V) : Prop := ∀ A ∈ Γ, Binary A

theorem Mini.binary (ht : Mini Γ t A) (hg : BinaryCtx Γ) : Binary A := by
  induction ht with
  | var h => exact hg _ (List.mem_of_getElem? h)
  | ap _ _ ih _ =>
    have h := ih hg
    rw [Binary] at h
    exact h.2
  | lam ha _ ih =>
    refine ⟨ha, ih ?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl | h
    · exact ha
    · exact hg _ h
  | gen _ ih =>
    refine ⟨rfl, ih ?_⟩
    intro T hT
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hT
    exact (hg _ hu).ren _
  | inst x _ ih =>
    have h := ih hg
    rw [Binary] at h
    exact h.2.inst x

def display (k : Nat) (e : Env V) (G : List Tree) : Ctx V :=
  G.map (fun t => eval k t e)

theorem display_pre (k : Nat) (G : List Tree) (e : Env V) (u : Dim) :
    display k e (G.map (·.act u)) = display k (e.pre u) G := by
  simp only [display, List.map_map, Function.comp_def, eval_act]

theorem display_ren (k : Nat) (G : List Tree) (e : Env V) (r : Ren V W) :
    display k (e.ren r) G = (display k e G).map (Ty.ren r) := by
  simp only [display, List.map_map, Function.comp_def, eval_ren]

theorem genBlock {F : Family} (G : List Tree) (k : Nat) (t : Tm)
    (h : ∀ ⦃V : World⦄ (e : Env V),
      Mini (display k (e.pre Dim.wk) G) t (F e))
    (b : Nat) (e : Env V) :
    Mini (display k (e.pre Dim.wk) G) t (bindBlock F b e) := by
  induction b generalizing V with
  | zero => exact h e
  | succ b ih =>
    apply Mini.gen
    simpa only [Env.pre_push, display_ren, Ctx.wk] using ih (e.push b)

/-- Open the block, giving the first k odd places the values prescribed by f. -/
theorem instBlock {F : Family} (hf : Natural F) {k : Nat} {e f : Env V}
    (h : Mini Γ t (bindBlock F k e)) (hbase : e.base = f.base)
    (heven : ∀ i, e.atPos (2*i) = f.atPos (2*i))
    (hodd : ∀ i, k ≤ i → e.atPos (2*i+1) = f.atPos (2*i+1)) :
    Mini Γ t (F f) := by
  induction k generalizing e with
  | zero =>
    have he : e = f := by
      cases e
      cases f
      congr 1
      funext i
      rcases Dim.parity i with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · exact heven _
      · exact hodd _ (by omega)
    subst f
    exact h
  | succ k ih =>
    simp only [bindBlock] at h
    have h' := Mini.inst (f.atPos (2*k+1)) h
    rw [bindBlock_natural hf k (Env.rel_set _ _ _)] at h'
    apply ih h' hbase
    · intro i
      simp [Env.set, show 2*i ≠ 2*k+1 by omega, heven]
    · intro i hi
      by_cases hx : i = k
      · subst i; simp [Env.set]
      · simp [Env.set, show 2*i ≠ 2*k by omega, hodd i (by omega)]

end FomegaCollapse.Target
