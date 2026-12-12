import FomegaCollapse.Terms

namespace FomegaCollapse.Tm

def lift (s : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | i+1 => (s i).ren Nat.succ

def sub (s : Nat → Tm) : Tm → Tm
  | var i => s i
  | ap f x => ap (sub s f) (sub s x)
  | lam t => lam (sub (lift s) t)

def first (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => var i

theorem ren_ren (r s : Nat → Nat) (t : Tm) :
    (t.ren r).ren s = t.ren (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | ap f x ih jh => simp only [ren, ih, jh]
  | lam t ih =>
    simp only [ren, ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sub_ren (r : Nat → Nat) (s : Nat → Tm) (t : Tm) :
    (t.ren r).sub s = t.sub (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | ap f x ih jh => simp only [ren, sub, ih, jh]
  | lam t ih =>
    simp only [ren, sub, ih]
    congr 2
    funext i
    cases i <;> rfl

@[simp] theorem sub_id (t : Tm) : t.sub var = t := by
  have h : lift var = var := by funext i; cases i <;> rfl
  induction t <;> simp_all only [sub]

@[simp] theorem sub_wk (a t : Tm) : (t.ren Nat.succ).sub (first a) = t := by
  rw [sub_ren]
  exact sub_id t

def D := lam (lam (ap (var 1) (ap (var 1) (var 0))))
def K := lam (lam (var 1))
def rep (f x : Tm) : Nat → Tm
  | 0 => x
  | n+1 => ap f (rep f x n)

def num (n : Nat) := lam (lam (rep (var 1) (var 0) n))

def seed : Nat → Tm
  | 0 => K
  | _+1 => D

def tail : Nat → Tm → Tm
  | 0, f => f
  | r+1, f => tail r (.ap f (seed r))

def square (f : Tm) : Tm :=
  .lam (.ap (f.ren Nat.succ) (.ap (f.ren Nat.succ) (.var 0)))

/-- The closed normal term separating endomorphism types at consecutive orders. -/
def witness (r : Nat) : Tm :=
  .lam (.lam (.lam (.ap (.ap (.ap (.var 0) (.ap (.var 2) (seed r)))
    (.ap (.var 2) (square (.var 1)))) (tail r (.var 1)))))

def chain (r : Nat) : Nat → Tm
  | 0 => seed r
  | n+1 => square (chain r n)

def Below : Nat → Tm → Prop
  | n, .var i => i < n
  | n, .lam t => Below (n+1) t
  | n, .ap f x => Below n f ∧ Below n x

end FomegaCollapse.Tm
