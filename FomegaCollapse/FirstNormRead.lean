import FomegaCollapse.FirstNormNames
import FomegaCollapse.NormalHeight

/-! Ground normal forms of order one are exactly saturated types. A partially
applied neutral constructor is tested on all remaining ground arguments. -/
namespace FomegaCollapse.Target
open Spine

variable {V : World} {K : List Kind} {p : Names V K} {k : Kind} {n : Nat}

private def ReadTail (p : Names V K) : (k : Kind) → Con K k → Prop
  | .star, a => ∃ A, read p A = a
  | .arr .star k, f => ∀ B : Ty V, ReadTail p k (.ap f (read p B))
  | .arr (.arr ..) _, _ => False

private theorem tail_of_sat (f : Con K (arity n))
    (h : ∀ a : Fin n → Ty V, ∃ A, read p A = sat f (fun i => read p (a i))) :
    ReadTail p (arity n) f := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    intro B
    apply ih (.ap f (read p B))
    intro a
    exact h (Fin.cases B a)

private theorem ne_lam (a : Con K .star) : ¬ Head a := by
  cases a <;> exact id

private theorem read_tail (hp : p.Full) (a : Con K k) (h : a.Fits 1)
    (hs : Safe 0 a) (hn : ¬ Head a) : ReadTail p k a := by
  induction a generalizing V with
  | @var K i x =>
    obtain ⟨n,rfl⟩ := kind_arity (k := i) h
    obtain ⟨y,rfl⟩ := hp n x
    apply tail_of_sat
    intro a
    exact ⟨.app y a, rfl⟩
  | @ap K j k f a ih jh =>
    have hle := h.1.order
    rw [Kind.order] at hle
    have ej := kind_star (k := j) (by omega)
    subst j
    have hn' : ¬ Head f := fun e => Nat.not_succ_le_zero _ (Nat.max_le.mp (hs.2.2 e)).1
    obtain ⟨B, e⟩ := jh hp h.2 hs.2.1 (ne_lam a)
    rw [← e]
    exact ih hp h.1 hs.1 hn' B
  | lam => exact False.elim (hn trivial)
  | arr a b ih jh =>
    obtain ⟨A, rfl⟩ := ih hp h.1 hs.1 (ne_lam a)
    obtain ⟨B, rfl⟩ := jh hp h.2 hs.2 (ne_lam b)
    exact ⟨.arr A B, rfl⟩
  | all j a ih =>
    obtain ⟨n,rfl⟩ := kind_arity h.1
    obtain ⟨A,rfl⟩ := ih (hp.up n) h.2 hs (ne_lam a)
    exact ⟨.all n A, rfl⟩

theorem read_exists (hp : p.Full) {a : Con K .star} (h : a.Fits 1) :
    ∃ A : Ty V, a.Conv (read p A) := by
  obtain ⟨A, e⟩ := read_tail hp (nf a) (nf_fits h) (normal_nf a) (ne_lam _)
  exact ⟨A,e.symm ▸ conv_nf a⟩

private def args : {k : Kind} → Con K k → Option Nat
  | _, .var _ => some 0
  | _, .ap f _ => (args f).map Nat.succ
  | _, _ => none

private theorem args_sat (f : Con K (arity n)) (a : Fin n → Con K .star)
    (m : Nat) (h : args f = some m) : args (sat f a) = some (m+n) := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    have e : args (Con.ap (j := .star) (k := arity n) f (a 0)) = some (m+1) :=
      congrArg (Option.map Nat.succ) h
    rw [sat, ih _ _ (m+1) e, Nat.succ_add]
    rfl

private theorem args_app (p : Names V K) (x : V n) (a : Fin n → Ty V) :
    args (read p (.app x a)) = some n := by
  have e := args_sat (.var (p x)) (fun i => read p (a i)) 0 rfl
  rw [Nat.zero_add] at e
  exact e

private theorem sat_inj {f g : Con K (arity n)} {a b : Fin n → Con K .star}
    (he : sat f a = sat g b) : f = g ∧ ∀ i, a i = b i := by
  induction n with
  | zero => exact ⟨he, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [sat, sat] at he
    obtain ⟨e, q⟩ := ih he
    obtain ⟨_,r,s⟩ := Con.ap.inj e
    refine ⟨eq_of_heq r, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact eq_of_heq s
    | succ i => exact q i

theorem read_injective (hp : p.Faithful) : Function.Injective (read p) := by
  intro A B e
  induction A generalizing K with
  | @app V n x a ih =>
    have t := congrArg args e
    rw [args_app] at t
    cases B with
    | @app _ m y b =>
      rw [args_app] at t
      have hm := Option.some.inj t
      subst m
      obtain ⟨hx,ha⟩ := sat_inj (n := n) (f := .var (p x)) (g := .var (p y))
        (a := fun i => read p (a i)) (b := fun i => read p (b i)) e
      have eh := hp _ (Con.var.inj hx)
      subst y
      exact congrArg (Ty.app x) (funext fun i => ih i hp (ha i))
    | arr | all => contradiction
  | arr A C ih jh =>
    cases B with
    | app x a =>
      have t := congrArg args e
      rw [args_app] at t
      contradiction
    | arr B D =>
      rw [read, read] at e
      rw [ih hp (Con.arr.inj e).1, jh hp (Con.arr.inj e).2]
    | all => contradiction
  | all n A ih =>
    cases B with
    | app x a =>
      have t := congrArg args e
      rw [args_app] at t
      contradiction
    | arr => contradiction
    | all m B =>
      rw [read, read] at e
      obtain ⟨hj,he⟩ := Con.all.inj e
      obtain rfl := arity_inj hj
      exact congrArg (Ty.all n) (ih (hp.up n) (eq_of_heq he))

theorem read_unique (hp : p.Faithful) {A B : Ty V} (h : (read p A).Conv (read p B)) :
    A = B :=
  read_injective hp (normal_unique h (safe_read p A) (safe_read p B))

end FomegaCollapse.Target
