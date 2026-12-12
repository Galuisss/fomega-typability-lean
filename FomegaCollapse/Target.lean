import FomegaCollapse.TargetRules

namespace FomegaCollapse.Target
variable {V : World} {Γ : Ctx V} {m : Tm}

def Env.clip (e : Env V) (k : Nat) : Env V :=
  ⟨e.base, fun i => if i % 2 = 0 ∨ i < 2*k then e.atPos i else .inl false⟩

/-- Fixed k is sufficient as soon as it covers the finitely many old slots
of the body. The new slots may change order or be projections. -/
theorem openBlock (t : Tree) {k : Nat} (hk : support t ≤ k) (e : Env V)
    (h : Mini Γ m (eval k (.blk t) (e.pre Dim.wk))) :
    Mini Γ m (eval k t e) := by
  have he : Env.Agree (e.clip k) e (support t) := by
    refine ⟨rfl, fun i hi => ?_⟩
    simp [Env.clip, show i < 2*k by omega]
  rw [← eval_agree k t he]
  apply instBlock (eval_natural k t) (f := e.clip k) h rfl
  · intro i
    simp [Env.start, Env.pre, Env.lookup, Env.clip]
  · intro i hi
    simp [Env.start, Env.clip, show (2*i+1)%2 = 1 by omega,
      show ¬ 2*i+1 < 2*k by omega]

end FomegaCollapse.Target

namespace FomegaCollapse

open Target

/-- All sufficiently large uniform truncations admit the required
variable-or-projection Curry derivation, for any assignment of free coordinates. -/
def Good (Γ : List Tree) (m : Tm) (A : Tree) : Prop :=
  ∃ d, ∀ k, d ≤ k → ∀ ⦃V : World⦄ (e : Env V), Mini (display k e Γ) m (eval k A e)

namespace Good

variable {Γ Δ : List Tree} {m f x : Tm} {A B t : Tree} {i : Nat}

theorem var (h : Γ[i]? = some A) : Good Γ (.var i) A := by
  refine ⟨0, fun k _ ⦃_⦄ e => Mini.var ?_⟩
  simp [display, List.getElem?_map, h]

theorem ap (hf : Good Γ f (.arr A B)) (hx : Good Γ x A) : Good Γ (.ap f x) B := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hx
  exact ⟨max a b, fun k hk ⦃_⦄ e =>
    Mini.ap (ha k (by omega) e) (hb k (by omega) e)⟩

theorem app (hf : Good Γ f (.arr A B)) (hx : Good Γ x A) : Good Γ (.ap f x) B :=
  hf.ap hx

theorem lam (h : Good (A::Γ) m B) : Good Γ (.lam m) (.arr A B) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, fun k hk ⦃_⦄ e => Mini.lam (binaryEval k A e) (h k hk e)⟩

theorem gen (h : Good (Γ.map (·.act Dim.wk)) m t) : Good Γ m (.blk t) := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, fun k hk ⦃V⦄ e => ?_⟩
  have hb : ∀ ⦃W : World⦄ (r : Env W),
      Mini (display k (r.pre Dim.wk) Γ) m (eval k t r) := by
    intro W r
    simpa only [display_pre] using h k hk r
  have hh := genBlock (F := eval k t) Γ k m hb k e.start
  rwa [Env.pre_start] at hh

theorem vac (h : Good Γ m (.blk (t.act Dim.wk))) : Good Γ m t := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, fun k hk ⦃V⦄ e => ?_⟩
  have hh := h k hk e
  simp only [eval] at hh
  have ht := instBlock (eval_natural _ _) (f := e.start) hh rfl
    (fun _ => rfl) (fun _ _ => rfl)
  rwa [eval_act, Env.pre_start] at ht

theorem act (h : Good Γ m t) (v : Dim) : Good (Γ.map (·.act v)) m (t.act v) := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, fun k hk ⦃V⦄ e => ?_⟩
  rw [display_pre, eval_act]
  exact h k hk _

theorem reopen (h : Good Γ m (.blk t)) (v u : Dim) (rel : Dim.wk ≫ᵈ u = v ≫ᵈ Dim.wk) :
    Good (Γ.map (·.act v)) m (.blk (t.act u)) := by
  obtain ⟨d, h⟩ := h
  refine ⟨max d (support t), fun k hk ⦃V⦄ e => ?_⟩
  have hb : ∀ ⦃W : World⦄ (r : Env W),
      Mini (display k (r.pre Dim.wk) (Γ.map (·.act v))) m (eval k (t.act u) r) := by
    intro W r
    rw [display_pre, ← Env.pre_comp, ← rel, Env.pre_comp, eval_act]
    exact openBlock t (by omega) (r.pre u) (h k (by omega) _)
  have hh := genBlock (F := eval k (t.act u)) _ k m hb k e.start
  rwa [Env.pre_start] at hh

theorem join (h : Good Γ m (.blk t)) (i : Bool) :
    Good Γ m (.blk (t.act (Dim.cutSlot i))) := by
  simpa using h.reopen Dim.id (Dim.cutSlot i) (by simp)

theorem hide (h : Good Γ m (.blk t)) :
    Good (Γ.map (·.act Dim.wk)) m (.blk (t.act Dim.unhide)) :=
  h.reopen Dim.wk Dim.unhide Dim.wk_unhide

theorem mono (h : Good Γ m A) (e : ∀ i T, Γ[i]? = some T → Good Δ (.var i) T) :
    Good Δ m A := by
  obtain ⟨d, h⟩ := h
  have haux : ∀ n, ∃ b, ∀ k, b ≤ k → ∀ ⦃V : World⦄ (r : Env V),
      ∀ i < n, ∀ T, Γ[i]? = some T → Mini (display k r Δ) (.var i) (eval k T r) := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k _ ⦃_⦄ r i hi => by omega⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      cases hi : Γ[n]? with
      | none =>
        refine ⟨b, fun k hk ⦃_⦄ r i hl T ht => ?_⟩
        by_cases heq : i = n
        · subst i; simp [hi] at ht
        · exact hb k hk r i (by omega) _ ht
      | some U =>
        obtain ⟨c,hc⟩ := e n U hi
        refine ⟨max b c, fun k hk ⦃_⦄ r i hl T ht => ?_⟩
        by_cases heq : i = n
        · subst i; rw [hi] at ht; cases ht; exact hc k (by omega) r
        · exact hb k (by omega) r i (by omega) _ ht
  obtain ⟨b,hb⟩ := haux Γ.length
  refine ⟨max d b, fun k hk ⦃V⦄ r => (h k (by omega) r).mono ?_⟩
  intro i T ht
  simp only [display, List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨U, hu, rfl⟩ := ht
  exact hb k (by omega) r i (List.getElem?_eq_some_iff.mp hu).choose _ hu

end Good

end FomegaCollapse

namespace FomegaCollapse
namespace Target

/-- The final judgments require just one free ground atom. -/
inductive OnlyBase : World where
  | b : OnlyBase 0

def initial : Env OnlyBase := ⟨.b, fun _ => .inl false⟩

end Target

theorem Good.restricted {Γ m t} (h : Good Γ m t) :
    ∃ (Δ : Ctx Target.OnlyBase) (A : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Target.Mini Δ m A := by
  obtain ⟨k,h⟩ := h
  exact ⟨_, _, by simp [Target.display], h k (Nat.le_refl _) Target.initial⟩

theorem Good.binary {Γ m t} (h : Good Γ m t) :
    ∃ (Δ : Ctx Target.OnlyBase) (A : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Target.BinaryCtx Δ ∧ Target.Binary A ∧ Target.Mini Δ m A := by
  obtain ⟨k,h⟩ := h
  refine ⟨_, _, by simp [Target.display], ?_, Target.binaryEval _ _ _,
    h k (Nat.le_refl _) Target.initial⟩
  intro T ht
  obtain ⟨U, _, rfl⟩ := List.mem_map.mp ht
  exact Target.binaryEval ..

theorem Good.typable {Γ m t} (h : Good Γ m t) :
    ∃ (Δ : Ctx Target.OnlyBase) (A : Ty Target.OnlyBase),
      Δ.length = Γ.length ∧ Has Δ m A := by
  obtain ⟨Δ,A,e,ht⟩ := h.restricted
  exact ⟨Δ,A,e,ht.has⟩

end FomegaCollapse
