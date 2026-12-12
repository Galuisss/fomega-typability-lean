import FomegaCollapse.NormalHeight
import FomegaCollapse.Hierarchy

namespace FomegaCollapse
open Tm

/-- All terms in this family have a single redex, at the root. -/
def exampleAt (n : Nat) : Tm := .ap (num n) (witness 1)

def Tm.nodes : Tm → Nat
  | .var _ => 1
  | .lam b => b.nodes + 1
  | .ap f x => f.nodes + x.nodes + 1

theorem Tm.num_size (n : Nat) : (num n).nodes = 2*n + 3 := by
  have h : (rep (.var 1) (.var 0) n).nodes = 2*n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep, nodes, nodes, ih]; omega
  rw [num,nodes,nodes,h]

theorem Tm.num_normal (n : Nat) : (num n).Normal := by
  change (rep (.var 1) (.var 0) n).Normal
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih, by simp⟩

theorem example_shape (n : Nat) :
    (exampleAt n).Below 0 ∧ (exampleAt n).nodes = 2*n + 33 ∧
    ∃ b x, exampleAt n = .ap (.lam b) x ∧ b.Normal ∧ x.Normal := by
  have hc : (num n).Below 0 := by
    change (rep (.var 1) (.var 0) n).Below 2
    induction n with
    | zero => exact Nat.zero_lt_succ _
    | succ n ih => exact ⟨by simp [Below], ih⟩
  refine ⟨⟨hc, witness_closed 1⟩,?_,_,witness 1,rfl,num_normal n,witness_normal 1⟩
  rw [exampleAt,nodes,num_size]
  rfl

variable {K : List Kind} {A : Con K .star} {r : Nat} {t : Tm}

/-- Iterating a fixed endomorphism needs only a fixed collection of types.
This holds for every numerical measure of judgment types. -/
theorem uniform_iteration (h : Ranked r [] t (.arr A A)) (μ : Weight) :
    ∃ H, ∀ n, Measured μ r H [] (.ap (num n) t) (.arr A A) := by
  obtain ⟨b,hb⟩ := h.measured μ
  let T := Con.arr A A
  let H := max b (max (μ A) (max (μ T) (μ (.arr T T))))
  have ha : μ A ≤ H := by unfold H; omega
  have ht : μ T ≤ H := by unfold H; omega
  have hT : μ (.arr T T) ≤ H := by unfold H; omega
  have hA : A.Fits r := h.fits.1
  have iter (n : Nat) : Measured μ r H [A,T] (rep (.var 1) (.var 0) n) A := by
    induction n with
    | zero => exact .var rfl hA ha
    | succ n ih => exact .ap (.var rfl h.fits ht) ih ha
  exact ⟨H,fun n => .ap (.lam (.lam (iter n) hA ht) h.fits hT)
    (hb.mono (Nat.le_max_left ..)) ht⟩

def HeightAt (r : Nat) (m : Tm) (H : Nat) : Prop :=
  ∃ (K : List Kind) (A : Con K .star), Measured normalHeight r H [] m A

def LeastHeight (r : Nat) (m : Tm) (H : Nat) : Prop :=
  HeightAt r m H ∧ ∀ b, HeightAt r m b → H ≤ b

theorem HeightAt.least {h} (h₀ : HeightAt r t h) : ∃ b, LeastHeight r t b := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases e : ∃ b, b < h ∧ HeightAt r t b
    · obtain ⟨b,hb,ht⟩ := e
      exact ih b hb ht
    · exact ⟨h,h₀,fun b ht => Nat.le_of_not_lt (fun hb => e ⟨b,hb,ht⟩)⟩

theorem second_order_bounded : ∃ H, ∀ n, HeightAt 2 (exampleAt n) H := by
  obtain ⟨H,h⟩ := uniform_iteration (Positive.witness 1) normalHeight
  exact ⟨H,fun n => ⟨_,_,h n⟩⟩

end FomegaCollapse
