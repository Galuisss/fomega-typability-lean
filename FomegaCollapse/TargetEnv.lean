import FomegaCollapse.Tree
import FomegaCollapse.Curry
import FomegaCollapse.Renaming

namespace FomegaCollapse.Target

variable {V W : World} {k : Nat}

/-- A binary variable or one of its two projections. -/
abbrev Pick (V : World) := Bool ⊕ V 2

def Pick.tpl : Pick V → Tpl V 2
  | .inl false => Ty.app (.hole 0) Fin.elim0
  | .inl true => Ty.app (.hole 1) Fin.elim0
  | .inr x => Tpl.atom x

def Pick.build : Pick V → Ty V → Ty V → Ty V
  | .inl false, l, _ => l
  | .inl true, _, r => r
  | .inr x, l, r => .app x (fun i => if i = 0 then l else r)

def Pick.ren (r : Ren V W) : Pick V → Pick W
  | .inl b => .inl b
  | .inr x => .inr (r x)

theorem Pick.tpl_ren (r : Ren V W) (x : Pick V) :
    (Pick.tpl x).ren (Ren.slots r 2) = Pick.tpl (Pick.ren r x) := by
  cases x with
  | inl b =>
    cases b <;> simp only [Pick.ren, Pick.tpl, Ty.ren, Ren.slots] <;>
      congr 1 <;> funext i <;> exact Fin.elim0 i
  | inr x => exact Tpl.atom_ren _ _

def Pick.Rel (s : Sub V W) : Pick V → Pick W → Prop
  | .inl b, y => y = .inl b
  | .inr x, y => s x = Pick.tpl y

theorem Pick.Rel.build {s : Sub V W} {x : Pick V} {y : Pick W} (h : Pick.Rel s x y)
    (l r : Ty V) :
    (Pick.build x l r).sub s = Pick.build y (l.sub s) (r.sub s) := by
  cases x with
  | inl b =>
    simp only [Pick.Rel] at h
    subst y
    cases b <;> rfl
  | inr a =>
    simp only [Pick.Rel] at h
    simp only [Pick.build, Ty.sub, h]
    cases y with
    | inl b => cases b <;> rfl
    | inr b =>
      simp only [Pick.tpl, Tpl.atom_run]
      congr 1
      funext i
      split <;> rfl

theorem Pick.Rel.wk {s : Sub V W} {x : Pick V} {y : Pick W} (h : Pick.Rel s x y) :
    Pick.Rel (Sub.lift s k) (Pick.ren Ren.wk x) (Pick.ren Ren.wk y) := by
  cases x with
  | inl b =>
    simp only [Pick.Rel] at h
    subst y
    rfl
  | inr a =>
    simp only [Pick.Rel] at h
    simp only [Pick.ren, Pick.Rel, Ren.wk, Sub.lift, h, Pick.tpl_ren]

structure Env (V : World) where
  base : V 0
  atPos : Nat → Pick V

namespace Env

def lookup (e : Env V) : Bool ⊕ Nat → Pick V
  | .inl b => .inl b
  | .inr i => e.atPos i

def pre (e : Env V) (v : Dim) : Env V := ⟨e.base, fun i => e.lookup (v i)⟩

def ren (r : Ren V W) (e : Env V) : Env W :=
  ⟨r e.base, fun i => Pick.ren r (e.atPos i)⟩

/-- The unbound positions of a block are filled with left projections. -/
def start (e : Env V) : Env V :=
  ⟨e.base, fun i => if i % 2 = 0 then e.atPos (i / 2) else .inl false⟩

def push (e : Env V) (i : Nat) : Env (Next V 2) :=
  ⟨.old e.base, fun j =>
    if j = 2 * i + 1 then .inr .top else Pick.ren Ren.wk (e.atPos j)⟩

def set (e : Env V) (i : Nat) (x : Pick V) : Env V :=
  ⟨e.base, fun j => if j = 2 * i + 1 then x else e.atPos j⟩

def Rel (s : Sub V W) (e : Env V) (f : Env W) : Prop :=
  s e.base = Tpl.atom f.base ∧ ∀ i, Pick.Rel s (e.atPos i) (f.atPos i)

theorem Rel.push {s : Sub V W} {e : Env V} {f : Env W}
    (h : Rel s e f) (i : Nat) : Rel (Sub.lift s 2) (e.push i) (f.push i) := by
  constructor
  · simp only [Env.push, Sub.lift, h.1, Tpl.atom_ren, Ren.wk]
  · intro j
    simp only [Env.push]
    split
    · rfl
    · exact (h.2 j).wk

theorem Rel.start {s : Sub V W} {e : Env V} {f : Env W} (h : Rel s e f) :
    Rel s e.start f.start := by
  refine ⟨h.1, fun i => ?_⟩
  simp only [Env.start]
  split
  · exact h.2 _
  · rfl

theorem rel_set (e : Env V) (i : Nat) (x : Pick V) :
    Rel (Sub.openAt (Pick.tpl x)) (e.push i) (e.set i x) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [push, set]
  split
  · rfl
  · cases e.atPos j <;> rfl

theorem pre_start (e : Env V) : e.start.pre Dim.wk = e := by
  cases e
  simp [pre, start, lookup]

theorem pre_push (e : Env V) (i : Nat) :
    (e.push i).pre Dim.wk = Env.ren Ren.wk (e.pre Dim.wk) := by
  simp only [push, pre, lookup, Dim.wk_apply, ren]
  congr 1
  funext n
  rw [ite_eq_right (by omega)]

theorem ren_pre (e : Env V) (v : Dim) (r : Ren V W) :
    (e.ren r).pre v = Env.ren r (e.pre v) := by
  simp only [pre, ren]
  congr 1
  funext i
  cases v i <;> rfl

theorem pre_comp (e : Env V) (u v : Dim) :
    e.pre (u ≫ᵈ v) = (e.pre v).pre u := by
  simp only [pre, Dim.comp_apply]
  congr 1
  funext i
  cases u i <;> rfl

end Env
end FomegaCollapse.Target
