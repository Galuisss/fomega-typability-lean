import Std

namespace FomegaCollapse

/-- Untyped terms in de Bruijn notation, with index zero nearest. -/
inductive Tm where
  | var (i : Nat)
  | ap (f x : Tm)
  | lam (t : Tm)
  deriving DecidableEq, Repr

namespace Tm

def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : Tm → Tm
  | var i => var (r i)
  | ap f x => ap (ren r f) (ren r x)
  | lam t => lam (ren (up r) t)

end Tm
end FomegaCollapse
