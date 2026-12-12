import FomegaCollapse.FirstReadTpl
import FomegaCollapse.FirstOrder

/-! Every saturated F₁ derivation gives an order-one derivation with explicit
constructor lambdas. No restriction on the arities or templates is required. -/

namespace FomegaCollapse

variable {V W : World} {K L : List Kind} {n : Nat}

namespace Target

/-- A variable can be read directly, while a general template is curried. -/
inductive Readable (q : Names V K) : {n : Nat} → Tpl V n → Con K (arity n) → Prop where
  | direct {n : Nat} {t : Tpl V n} {c : Con K (arity n)} (h : Image q t c) : Readable q t c
  | tpl {n : Nat} (t : Tpl V n) : Readable q t (readTpl q t)

theorem Readable.sat {q : Names V K} {t : Tpl V n} {c : Con K (arity n)}
    (h : Readable q t c) (a : Fin n → Ty V) :
    Con.Conv (Target.sat c (fun i => read q (a i))) (read q (Tpl.run t a)) := by
  cases h with
  | direct h => exact h.sat a
  | tpl => exact readTpl_sat q t a

theorem Readable.wk {q : Names V K} {t : Tpl V n} {c : Con K (arity n)}
    (h : Readable q t c) (j : Nat) :
    Readable (q.up j) (t.ren (Ren.slots Ren.wk n)) (c.ren KRen.wk) := by
  cases h with
  | direct h => exact .direct (h.wk j)
  | tpl =>
    rw [readTpl_ren q (q.up j) Ren.wk KRen.wk (by intros; rfl)]
    exact .tpl _

theorem read_sub_full (p : Names V K) (q : Names W L) (r : Sub V W) (s : KSub K L)
    (e : ∀ ⦃i⦄ (x : V i), Readable q (r x) (s (p x))) (A : Ty V) :
    Con.Conv ((read p A).sub s) (read q (A.sub r)) := by
  induction A generalizing W K L with
  | app x a ih =>
    rw [read, Ty.sub, sat_sub, Con.sub]
    exact .trans (sat_conv _ _ _ _ (.refl _) (fun i => ih i p q r s e)) ((e x).sat (fun i => (a i).sub r))
  | arr _ _ ih jh => exact .arr (ih p q r s e) (jh p q r s e)
  | all j _ ih =>
    refine .all (ih _ _ _ _ ?_)
    intro i x
    cases x with
    | old x => exact (e x).wk j
    | top => exact .direct (.atom Next.top)

theorem read_open (p : Names V K) (t : Tpl V n) (A : Ty (Next V n)) :
    Con.Conv ((read (p.up n) A).openAt (readTpl p t))
      (read p (A.sub (Sub.openAt t))) := by
  apply read_sub_full (p.up n) p _ (KSub.first (readTpl p t))
  intro i x
  cases x with
  | old y => exact .direct (.atom y)
  | top => exact .tpl t

def emptyNames : Names (fun _ => Empty) [] := fun ⦃_⦄ x => nomatch x

end Target

open Target
variable {Γ : Ctx V} {m : Tm} {A : Ty V}

theorem Has.toRanked (ht : Has Γ m A) (ρ : Names V K) :
    Ranked 1 (Γ.map (read ρ)) m (read ρ A) := by
  induction ht generalizing K with
  | var h => exact .var (by simp [List.getElem?_map, h]) (read_fits ..)
  | ap _ _ ih jh => exact .ap (ih ρ) (jh ρ)
  | lam _ ih => exact .lam (ih ρ) (read_fits ..)
  | @gen V Γ t n a _ ih =>
    apply Ranked.gen _ (arity_le n)
    have e (T : Ty V) := read_ren ρ (ρ.up n) Ren.wk KRen.wk (by intros; rfl) T
    simpa only [Ctx.wk, OCtx.wk, List.map_map, Function.comp_def, e] using ih (ρ.up n)
  | inst t _ ih =>
    exact .conv (.inst (readTpl ρ t) (ih ρ) (readTpl_fits ρ t))
      (read_open ρ t _) (read_fits ..)

/-- For typability alone, even an infinite stock of free constructor names
can be specialized to a single ground variable. -/
theorem Has.ranked_one (ht : Has Γ m A) :
    ∃ (Δ : OCtx [.star]) (B : Con [.star] .star), Δ.length = Γ.length ∧ Ranked 1 Δ m B := by
  let s : Sub V OnlyBase := fun ⦃_⦄ _ => .app (.old .b) Fin.elim0
  have h := (ht.sub s).toRanked singletonNames
  refine ⟨_, _, ?_, h⟩
  simp

end FomegaCollapse
