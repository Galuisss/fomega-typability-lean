import FomegaCollapse.PositiveNormal
import FomegaCollapse.RankRules

/-! Closed normal terms need no positive order for ordinary typability. -/
namespace FomegaCollapse

private def bottom (V : List Kind) : Con V .star := .all .star (.var .top)

private theorem bottom_fits (V : List Kind) : (bottom V).Fits 0 :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem normal_aux (m : Tm) (n : Nat) (hn : m.Normal) (hc : m.Below n) :
    ∃ A, Ranked 0 (List.replicate n (bottom [])) m A ∧
      ((∀ b, m ≠ .lam b) → ∀ B, B.Fits 0 → Ranked 0 (List.replicate n (bottom [])) m B) := by
  induction m generalizing n with
  | var i =>
    have ht : Ranked 0 (List.replicate n (bottom [])) (.var i) (bottom []) :=
      .var (by simp [show i < n from hc]) (bottom_fits _)
    exact ⟨_,ht,fun _ B hb => .inst B ht hb⟩
  | ap f x ih jh =>
    obtain ⟨A,ha,_⟩ := jh n hn.2.1 hc.2
    obtain ⟨_,_,hf⟩ := ih n hn.1 hc.1
    have use (B : Con [] .star) (hb : B.Fits 0) : Ranked 0 (List.replicate n (bottom [])) (.ap f x) B :=
      .ap (hf hn.2.2 (.arr A B) ⟨ha.fits,hb⟩) ha
    exact ⟨_, use _ (bottom_fits _), fun _ => use⟩
  | lam t ih =>
    obtain ⟨A,ha,_⟩ := ih (n+1) hn hc
    rw [List.replicate_succ] at ha
    exact ⟨_,.lam ha (bottom_fits _),fun h => (h t rfl).elim⟩

theorem normal_typable {m : Tm} (hc : m.Below 0) (hn : m.Normal) :
    ∃ A : Con [] .star, Ranked 0 [] m A := by
  obtain ⟨A,hA,_⟩ := normal_aux m 0 hn hc
  exact ⟨A,hA⟩

theorem witness_order_zero (r : Nat) :
    ∃ A : Con [] .star, Ranked 0 [] (Tm.witness r) A :=
  normal_typable (Tm.witness_closed r) (Tm.witness_normal r)

end FomegaCollapse
