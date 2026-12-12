import FomegaCollapse.MatrixModel
import FomegaCollapse.TargetBridge
import FomegaCollapse.RankRules
import FomegaCollapse.Confluence

/-! Four constructor equations distinguish a higher-order intermediate kind
from every kind of order at most one. The substitutions may have free variables. -/

namespace FomegaCollapse.Matrix
open Kind Target

variable {V : List Kind} {k i : Kind}

structure Square (A C : Con V .star)
    (X : Con V (.arr .star (.arr .star k))) (G H : Con V (.arr k .star)) : Prop where
  ac₀ : (G.ap ((X.ap A).ap C)).Conv A
  ac₁ : (H.ap ((X.ap A).ap C)).Conv C
  ca₀ : (G.ap ((X.ap C).ap A)).Conv C
  ca₁ : (H.ap ((X.ap C).ap A)).Conv A

/-- The four equations can share one arrow spine. The common tail uses
both observers, the encoder and both observations. -/
theorem square_iff_one (A C : Con V .star)
    (X : Con V (.arr .star (.arr .star k))) (G H : Con V (.arr k .star)) :
    let f := (X.ap A).ap C
    let g := (X.ap C).ap A
    let z := (G.ap f).arr (H.ap f)
    Square A C X G H ↔
      ((G.ap f).arr ((H.ap f).arr ((G.ap g).arr ((H.ap g).arr z)))).Conv
      (A.arr (C.arr (C.arr (A.arr z)))) := by
  intro f g z
  constructor
  · intro s
    exact .arr s.ac₀ (.arr s.ac₁ (.arr s.ca₀ (.arr s.ca₁ (.refl z))))
  · intro h
    obtain ⟨a,h⟩ := h.arr_inj
    obtain ⟨b,h⟩ := h.arr_inj
    obtain ⟨c,h⟩ := h.arr_inj
    exact ⟨a,b,c,h.arr_inj.1⟩

/-- The two rows have opposite order in the two observations. -/
theorem impossible (hk : k.order ≤ 1) (A B : Con V .star) (C : Con (i :: V) .star)
    (X : Con V (.arr .star (.arr .star k))) (G H : Con V (.arr k .star)) :
    ¬ Square (.arr A B) (.all i C) X G H := by
  intro s
  let U := Con.arr A B
  let W := Con.all i C
  let f := (X.ap U).ap W
  let g := (X.ap W).ap U
  have h₀ : quad .star (run U) (run W) (run W) (run U) := Or.inl (Nat.zero_le _)
  have h₁ : quad .star (run W) (run U) (run U) (run W) := Or.inr (Nat.zero_le _)
  have hfg : quad k (run f) (run g) (run g) (run f) := run_quad X h₀ h₁
  refine no_cross hk hfg ?_ ?_
  · intro h
    have e : Nat.le (run (H.ap f)) (run (H.ap g)) := run_mono H h
    have hi : run (H.ap f) = (1 : Nat) := eval_conv s.ac₁ _
    have lo : run (H.ap g) = (0 : Nat) := eval_conv s.ca₁ _
    rw [hi,lo] at e
    exact Nat.not_succ_le_zero _ e
  · intro h
    have e : Nat.le (run (G.ap g)) (run (G.ap f)) := run_mono G h
    have hi : run (G.ap g) = (1 : Nat) := eval_conv s.ca₀ _
    have lo : run (G.ap f) = (0 : Nat) := eval_conv s.ac₀ _
    rw [hi,lo] at e
    exact Nat.not_succ_le_zero _ e

theorem impossible_arity (m : Nat) (A B : Con V .star) (C : Con (i :: V) .star)
    (X : Con V (.arr .star (.arr .star (arity m))))
    (G H : Con V (.arr (arity m) .star)) :
    ¬ Square (.arr A B) (.all i C) X G H :=
  impossible (arity_le m) A B C X G H

abbrev Slot := Kind.arr (arity 2) .star

def pair (A B : Con V .star) : Con V Slot :=
  .lam (.ap (.ap (.var .top) (A.ren KRen.wk)) (B.ren KRen.wk))

def encode (V : List Kind) : Con V (.arr .star (.arr .star Slot)) :=
  .lam (.lam (pair (.var (.old .top)) (.var .top)))

def decode (V : List Kind) (b : Bool) : Con V (.arr Slot .star) :=
  .lam (.ap (.var .top) (project _ b))

private theorem pair_sub {W : List Kind} (A B : Con V .star) (s : KSub V W) :
    (pair A B).sub s = pair (A.sub s) (B.sub s) := by
  simp only [pair,Con.sub,Con.sub_wk]
  rfl

theorem encode_beta (A B : Con V .star) :
    (((encode V).ap A).ap B).Conv (pair A B) := by
  have e : ((encode V).ap A).Conv (.lam (pair (A.ren KRen.wk) (.var .top))) := by
    refine .trans (.beta _ _) ?_
    simp only [Con.openAt,Con.sub,pair_sub,KSub.lift,KSub.first]
    exact .refl _
  refine .trans (.ap e (.refl _)) (.trans (.beta _ _) ?_)
  rw [Con.openAt,pair_sub]
  have e' := Con.open_wk A B
  rw [Con.openAt] at e'
  rw [e']
  exact .refl _

theorem decode_beta (A B : Con V .star) (b : Bool) :
    ((decode V b).ap (pair A B)).Conv (if b then B else A) := by
  have e : ((decode V b).ap (pair A B)).Conv ((pair A B).ap (project V b)) := by
    cases b <;> exact .beta _ _
  refine e.trans (.trans (.beta _ _) ?_)
  simp only [Con.openAt, Con.sub, KSub.first]
  have ea := Con.open_wk A (project V b)
  have eb := Con.open_wk B (project V b)
  rw [Con.openAt] at ea eb
  rw [ea, eb]
  have p := project_beta b (fun i => if i = 0 then A else B)
  cases b <;> exact p

theorem solution (A C : Con V .star) :
    Square A C (encode V) (decode V false) (decode V true) where
  ac₀ := .trans (.ap (.refl _) (encode_beta _ _)) (decode_beta A C false)
  ac₁ := .trans (.ap (.refl _) (encode_beta _ _)) (decode_beta A C true)
  ca₀ := .trans (.ap (.refl _) (encode_beta _ _)) (decode_beta C A false)
  ca₁ := .trans (.ap (.refl _) (encode_beta _ _)) (decode_beta C A true)

/-- Exact order required for the three unknowns. The observed types may
themselves have arbitrary internal order. -/
theorem threshold (r : Nat) (A B : Con V .star) (C : Con (i :: V) .star) :
    (∃ (k : Kind) (X : Con V (.arr .star (.arr .star k))) (G H : Con V (.arr k .star)),
      X.Fits r ∧ G.Fits r ∧ H.Fits r ∧ Square (.arr A B) (.all i C) X G H) ↔ 3 ≤ r := by
  constructor
  · rintro ⟨k,X,G,H,_,hg,_,s⟩
    have h : 1 < k.order := Nat.lt_of_not_ge (fun e => impossible e A B C X G H s)
    exact Nat.le_trans (Nat.succ_le_succ h) (Nat.max_le.mp hg.order).1
  · intro hr
    refine ⟨Slot,encode V,decode V false,decode V true,?_,?_,?_,solution _ _⟩
    all_goals
      apply Con.Fits.mono _ hr
      simp [encode,decode,pair,project,Con.Fits,Con.ren,Slot,arity,Kind.order]

end FomegaCollapse.Matrix
