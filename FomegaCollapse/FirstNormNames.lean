import FomegaCollapse.FirstRead

/-! The name supply of a source kind context, restricted to first-order
variables. The maps are preserved by quantifier extension and slot opening. -/
namespace FomegaCollapse.Target

variable {V : World} {K : List Kind} {n i : Nat} {j k : Kind}

theorem arity_inj : Function.Injective arity := by
  intro m n e
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n => exact congrArg Nat.succ (ih (Kind.arr.inj e).2)

theorem kind_star (h : k.order ≤ 0) : k = .star := by
  cases k with
  | star => rfl
  | arr j k => simp [Kind.order] at h

theorem kind_arity (h : k.order ≤ 1) : ∃ n, k = arity n := by
  induction k with
  | star => exact ⟨0, rfl⟩
  | arr j k _ ih =>
    rw [Kind.order] at h
    have e := kind_star (k := j) (by omega)
    obtain ⟨n,rfl⟩ := ih (by omega)
    exact ⟨n+1, by rw [e]; rfl⟩

abbrev FirstWorld (K : List Kind) : World := fun n => KVar K (arity n)

def firstNames (K : List Kind) : Names (FirstWorld K) K := fun ⦃_⦄ x => x

def Names.Full (p : Names V K) : Prop := ∀ n, Function.Surjective (@p n)
def Names.Faithful (p : Names V K) : Prop := ∀ n, Function.Injective (@p n)

theorem first_full (K : List Kind) : (firstNames K).Full :=
  fun _ x => ⟨x, rfl⟩

theorem first_faithful (K : List Kind) : (firstNames K).Faithful :=
  fun _ _ _ h => h

variable {p : Names V K}

theorem Names.Faithful.up (h : p.Faithful) (n : Nat) : (p.up n).Faithful := by
  intro m x y e
  cases x <;> cases y
  · simp only [Names.up, KVar.old.injEq] at e
    exact congrArg Next.old (h _ e)
  · contradiction
  · contradiction
  · rfl

theorem Names.Full.up (h : p.Full) (n : Nat) : (p.up n).Full := by
  intro m x
  have aux (k : Kind) (x : KVar (arity n :: K) k) (e : k = arity m) :
      ∃ y : Next V n m, HEq (p.up n y) x := by
    cases x with
    | top =>
      have hn := arity_inj e
      subst m
      exact ⟨.top, HEq.rfl⟩
    | old x =>
      subst k
      obtain ⟨y,rfl⟩ := h m x
      exact ⟨.old y, HEq.rfl⟩
  obtain ⟨y,hy⟩ := aux _ x rfl
  exact ⟨y, eq_of_heq hy⟩

namespace Template

private theorem var_ext (n : Nat) (x : KVar (ext K n) j) :
    (∃ y : KVar K j, wk n y = x) ∨
    (∃ i : Fin n, j = .star ∧ HEq (hole (K := K) i) x) := by
  induction n generalizing K with
  | zero => exact .inl ⟨x,rfl⟩
  | succ n ih =>
    rcases ih (K := .star :: K) x with ⟨y,rfl⟩ | ⟨i,rfl,hi⟩
    · cases y with
      | top => exact .inr ⟨0, rfl, HEq.rfl⟩
      | old z => exact .inl ⟨z,rfl⟩
    · exact .inr ⟨i.succ, rfl, hi⟩

theorem names_full (h : p.Full) (n : Nat) : (names p n).Full := by
  intro m x
  rcases var_ext n x with ⟨y,rfl⟩ | ⟨i,he,hi⟩
  · obtain ⟨z,rfl⟩ := h m y
    exact ⟨.old z,rfl⟩
  · have hm : m = 0 := arity_inj he
    subst m
    exact ⟨.hole i, eq_of_heq hi⟩

end Template
end FomegaCollapse.Target
