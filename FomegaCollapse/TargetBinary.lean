import FomegaCollapse.TargetEval

namespace FomegaCollapse.Target
variable {V W : World} {n : Nat} {A : Ty V}

/-- Only nullary and binary variables occur, and only binary variables
are quantified. A nullary variable is therefore always free. -/
def Binary : {V : World} → Ty V → Prop
  | _, .app (n := n) _ a => (n = 0 ∨ n = 2) ∧ ∀i, Binary (a i)
  | _, .arr T U => Binary T ∧ Binary U
  | _, .all k T => k = 2 ∧ Binary T

theorem Binary.ren (h : Binary A) (r : Ren V W) : Binary (A.ren r) := by
  induction A generalizing W with
  | app x a ih =>
    rw [Binary] at h
    exact ⟨h.1, fun i => ih i (h.2 i) r⟩
  | arr T U ih jh =>
    rw [Binary] at h
    exact ⟨ih h.1 r, jh h.2 r⟩
  | all k T ih =>
    rw [Binary] at h
    exact ⟨h.1, ih h.2 _⟩

inductive Allowed (V : World) : {n : Nat} → Tpl V n → Prop where
  | var {i : Nat} (x : V i) : Allowed V (Tpl.atom x)
  | prj (b : Bool) : Allowed V (Pick.tpl (.inl b))

theorem Allowed.ren {t : Tpl V n} (h : Allowed V t) (r : Ren V W) :
    Allowed W (t.ren (Ren.slots r n)) := by
  cases h with
  | var x => rw [Tpl.atom_ren]; exact Allowed.var _
  | prj b => rw [Pick.tpl_ren]; exact Allowed.prj b

theorem Allowed.run {t : Tpl V n} (h : Allowed V t) (a : Fin n → Ty V)
    (hn : n = 0 ∨ n = 2) (ha : ∀ i, Binary (a i)) : Binary (Tpl.run t a) := by
  cases h with
  | var x => exact ⟨hn, ha⟩
  | prj b => cases b with
    | false => exact ha 0
    | true => exact ha 1

theorem Binary.sub (h : Binary A) (s : Sub V W) (hs : ∀ ⦃i⦄ (x : V i), Allowed W (s x)) :
    Binary (A.sub s) := by
  induction A generalizing W with
  | app x a ih =>
    rw [Binary] at h
    exact (hs x).run _ h.1 (fun i => ih i (h.2 i) s hs)
  | arr T U ih jh =>
    rw [Binary] at h
    exact ⟨ih h.1 s hs, jh h.2 s hs⟩
  | all k T ih =>
    rw [Binary] at h
    refine ⟨h.1, ih h.2 (Sub.lift s k) ?_⟩
    intro i x
    cases x with
    | top => exact Allowed.var Next.top
    | old x => exact (hs x).ren Ren.wk

theorem Binary.inst {A : Ty (Next V 2)} (h : Binary A) (x : Pick V) :
    Binary (A.sub (Sub.openAt (Pick.tpl x))) := by
  apply h.sub
  intro i y
  cases y with
  | old a => exact Allowed.var a
  | top =>
    cases x with
    | inl b => exact Allowed.prj b
    | inr z => exact Allowed.var z

theorem binaryBlock {F : Family} (h : ∀ ⦃V : World⦄ (e : Env V), Binary (F e))
    (k : Nat) (e : Env V) : Binary (bindBlock F k e) := by
  induction k generalizing V with
  | zero => exact h e
  | succ k ih => exact ⟨rfl, ih _⟩

theorem binaryEval (k : Nat) (t : Tree) (e : Env V) : Binary (eval k t e) := by
  induction t generalizing V with
  | base => exact ⟨.inl rfl, fun i => Fin.elim0 i⟩
  | arr A B ih jh => exact ⟨ih e, jh e⟩
  | blk t ih => exact binaryBlock (F := eval k t) (fun ⦃_⦄ e => ih e) k e.start
  | sel c l r ih jh =>
    rw [eval]
    cases e.atPos c with
    | inl b => cases b; exact ih e; exact jh e
    | inr x =>
      refine ⟨.inr rfl, ?_⟩
      intro i
      change Binary (if i = 0 then eval k l e else eval k r e)
      split
      · exact ih e
      · exact jh e

end FomegaCollapse.Target
