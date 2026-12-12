import FomegaCollapse.Private
import FomegaCollapse.Pack
import FomegaCollapse.Sigma

namespace FomegaCollapse
open Code Fam

structure Form where
  pos : Fam Point
  core : Fam Point
  read : Dim → Point → Point → Tree

namespace Form
def neg (A : Form) := A.core.neg

def pull (A : Form) (u : Dim) : Form where
  pos := A.pos.pull u
  core := A.core.pull u
  read v := A.read (u ≫ᵈ v)

def observe (A : Form) (u : Dim) (x t : Point) : Tree :=
  .blk (A.read (u ≫ᵈ Dim.wk) (A.pos.act u Dim.wk x) t)

def pc (a : Code) := fst •ₐ a
def nc (a : Code) := fst •ₐ (snd •ₐ a)
def rc (a : Code) := snd •ₐ (snd •ₐ a)

structure Real (A : Form) (a : Code) : Prop where
  pos : A.pos.Valid (pc a)
  core : A.core.Valid (nc a)
  pm : A.pos.Modest
  nm : A.core.Modest
  nat ⦃u : Dim⦄ (v : Dim) ⦃x y : Point⦄ : A.pos.ok u x → A.core.ok u y →
    (A.read u x y).act v = A.read (u ≫ᵈ v) (A.pos.act u v x) (A.core.act u v y)
  read ⦃u : Dim⦄ ⦃x y : Point⦄ ⦃p q : Code⦄ : A.pos.real u x p → A.core.real u y q →
    rc a •ₐ ofDim u •ₐ p •ₐ q = ofTree (A.read u x y)

def Ok (A : Form) := ∃ a, A.Real a

@[simp] theorem pull_id (A : Form) : A.pull Dim.id = A := by simp [pull]
theorem pull_comp (A : Form) (u v : Dim) : (A.pull u).pull v = A.pull (u ≫ᵈ v) := by
  simp [pull, Fam.pull_comp, Dim.comp_assoc]

@[simp] theorem pull_pos (A : Form) (u : Dim) : (A.pull u).pos = A.pos.pull u := rfl
@[simp] theorem pull_core (A : Form) (u : Dim) : (A.pull u).core = A.core.pull u := rfl
@[simp] theorem pull_neg (A : Form) (u : Dim) : (A.pull u).neg = A.neg.pull u := neg_pull ..
@[simp] theorem pull_read (A : Form) (u v : Dim) :
    (A.pull u).read v = A.read (u ≫ᵈ v) := rfl
@[simp] theorem pull_observe (A : Form) (u v : Dim) :
    (A.pull u).observe v = A.observe (u ≫ᵈ v) := by
  funext x t
  simp [observe, Dim.comp_assoc]

variable {A B : Form} {a b : Code}

theorem Real.neg (h : A.Real a) : A.neg.Valid (Fam.negCode •ₐ nc a) := h.core.neg

def pullCode := cl% (fun a u => pair
  (Fam.pullCode •ₐ (fst •ₐ a) •ₐ u)
  (pair (Fam.pullCode •ₐ (fst •ₐ (snd •ₐ a)) •ₐ u)
    (cl% (fun v => snd •ₐ (snd •ₐ a) •ₐ (dimComp •ₐ u •ₐ v)))))

theorem Real.pull (h : A.Real a) (u : Dim) : (A.pull u).Real (pullCode •ₐ a •ₐ ofDim u) where
  pos := by simpa [pc, pullCode] using h.pos.pull u
  core := by simpa [nc, pullCode] using h.core.pull u
  pm := h.pm.pull u
  nm := h.nm.pull u
  nat := by
    intro v w x y hx hy
    simpa [Dim.comp_assoc] using h.nat (u := u ≫ᵈ v) w hx hy
  read := by
    intro v x y p q hx hy
    simpa [rc, pullCode] using h.read (u := u ≫ᵈ v) hx hy

theorem Ok.pull (h : A.Ok) (u : Dim) : (A.pull u).Ok := by
  obtain ⟨_,ha⟩ := h
  exact ⟨_,ha.pull u⟩

structure Function {X : Type} (A : Fam X) (f : Dim → X → Form) (p : Code) : Prop where
  app (v : Dim) ⦃x : X⦄ ⦃q : Code⦄ : A.real v x q → (f v x).Real (p •ₐ ofDim v •ₐ q)
  nat (v w : Dim) ⦃x : X⦄ : A.ok v x → (f v x).pull w = f (v ≫ᵈ w) (A.act v w x)

/-- Constant pointed object, for choosing the final tests. -/
def singleton : Fam Point where
  real _ x _ := x = default
  act _ _ _ := default
  glue _ _ _ _ := default
  pt _ := default

def atom : Form := ⟨singleton, singleton, fun _ _ _ => .base⟩

instance : Inhabited Form := ⟨atom⟩

end Form
end FomegaCollapse
