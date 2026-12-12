import FomegaCollapse.World

namespace FomegaCollapse

/-- A finite type tree. In a block, even positions come from the outer
world and odd positions are private binary constructor variables. -/
inductive Tree where
  | base
  | sel (c : Nat) (l r : Tree)
  | arr (a b : Tree)
  | blk (t : Tree)
  deriving DecidableEq, Repr

namespace Tree

def choose : Bool ⊕ Nat → Tree → Tree → Tree
  | .inl false, l, _ => l
  | .inl true, _, r => r
  | .inr c, l, r => .sel c l r

def act : Tree → Dim → Tree
  | .base, _ => .base
  | .sel c l r, u => choose (u c) (l.act u) (r.act u)
  | .arr a b, u => .arr (a.act u) (b.act u)
  | .blk t, u => .blk (t.act u.lift)

@[simp] theorem act_base (u : Dim) : base.act u = base := rfl

theorem act_sel (c : Nat) (l r : Tree) (u : Dim) :
    (sel c l r).act u = choose (u c) (l.act u) (r.act u) := rfl

@[simp] theorem act_arr (a b : Tree) (u : Dim) :
    (arr a b).act u = arr (a.act u) (b.act u) := rfl

@[simp] theorem act_blk (t : Tree) (u : Dim) :
    (blk t).act u = blk (t.act u.lift) := rfl

@[simp] theorem act_id (t : Tree) : t.act Dim.id = t := by
  induction t <;> simp_all [act_sel, choose]

theorem act_comp (t : Tree) (u v : Dim) :
    (t.act u).act v = t.act (u ≫ᵈ v) := by
  induction t generalizing u v with
  | base => rfl
  | arr a b ih jh => simp only [act_arr, ih, jh]
  | blk t ih => simp only [act_blk, ih, Dim.lift_comp]
  | sel c l r ih jh =>
    rw [act_sel, act_sel, Dim.comp_apply]
    cases u c with
    | inl b => cases b <;> simp [choose, ih, jh]
    | inr d => simp only [choose, act_sel, Dim.act_inr, ih, jh]

end Tree
end FomegaCollapse
