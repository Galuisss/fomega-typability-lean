import FomegaCollapse.Spine

/-! Elimination by order. One bottom-up pass handles the entire application
spine of a curried function, including heads exposed by earlier contractions. -/

namespace FomegaCollapse.Spine

variable {V W : List Kind} {i k : Kind} {d n : Nat}

def height : {V : List Kind} → {k : Kind} → Con V k → Nat
  | _, _, .var _ => 0
  | _, _, .ap f a => max (height f) (height a) + 1
  | _, _, .lam a => height a + 1
  | _, _, .arr a b => max (height a) (height b) + 1
  | _, _, .all _ a => height a + 1

/-- The root constructor is a type-level abstraction. -/
def Head : {V : List Kind} → {k : Kind} → Con V k → Prop
  | _, _, .lam _ => True
  | _, _, _ => False

/-- The order of each redex is at most d. -/
def Safe (d : Nat) : {V : List Kind} → {k : Kind} → Con V k → Prop
  | _, _, .var _ => True
  | _, _, .ap (j := i) (k := k) f a =>
    Safe d f ∧ Safe d a ∧ (Head f → (Kind.arr i k).order ≤ d)
  | _, _, .lam a => Safe d a
  | _, _, .arr a b => Safe d a ∧ Safe d b
  | _, _, .all _ a => Safe d a

@[simp] theorem ren_height (t : Con V k) (r : KRen V W) :
    height (t.ren r) = height t := by
  induction t generalizing W <;> simp_all only [Con.ren, height]

theorem ren_head (t : Con V k) (r : KRen V W) :
    Head (t.ren r) ↔ Head t := by cases t <;> rfl

theorem Safe.ren {t : Con V k} (h : Safe d t) (r : KRen V W) : Safe d (t.ren r) := by
  induction t generalizing W with
  | var => trivial
  | ap f a ih jh => exact ⟨ih h.1 r, jh h.2.1 r, fun e => h.2.2 ((ren_head f r).mp e)⟩
  | lam a ih => exact ih h (r.lift _)
  | arr a b ih jh => exact ⟨ih h.1 r,jh h.2 r⟩
  | all j a ih => exact ih h (r.lift j)

theorem sub_height (t : Con V k) (s : KSub V W)
    (hs : ∀ ⦃j⦄ (x : KVar V j), height (s x) ≤ n) :
    height (t.sub s) ≤ height t + n := by
  induction t generalizing W with
  | var x => simpa only [Con.sub,height,Nat.zero_add] using hs x
  | ap _ _ ih jh | arr _ _ ih jh =>
    simp only [Con.sub,height]
    have := ih s hs
    have := jh s hs
    omega
  | lam a ih | all _ a ih =>
    have e := ih (KSub.lift s _) (by
      intro j x
      cases x with
      | top => exact Nat.zero_le _
      | old y => simpa only [KSub.lift,ren_height] using hs y)
    simp only [Con.sub,height]
    omega

def Clean (d : Nat) (s : KSub V W) : Prop :=
  ∀ ⦃j⦄ (x : KVar V j), Safe d (s x) ∧ (Head (s x) → j.order ≤ d)

theorem Clean.lift {s : KSub V W} (h : Clean d s) (i : Kind) : Clean d (KSub.lift s i) := by
  intro j x
  cases x with
  | top => exact ⟨True.intro, False.elim⟩
  | old y => exact ⟨(h y).1.ren KRen.wk, fun e => (h y).2 ((ren_head _ _).mp e)⟩

theorem Clean.head {s : KSub V W} (h : Clean d s) (t : Con V k)
    (e : Head (t.sub s)) : Head t ∨ k.order ≤ d := by
  cases t with
  | var x => exact .inr ((h x).2 e)
  | lam => exact .inl trivial
  | _ => exact False.elim e

theorem Safe.sub {t : Con V k} {s : KSub V W} (h : Safe d t) (hs : Clean d s) :
    Safe d (t.sub s) := by
  induction t generalizing W with
  | var x => exact (hs x).1
  | ap f a ih jh =>
    exact ⟨ih h.1 hs,jh h.2.1 hs,fun e => (hs.head f e).elim h.2.2 id⟩
  | lam a ih => exact ih h (hs.lift _)
  | arr a b ih jh => exact ⟨ih h.1 hs,jh h.2 hs⟩
  | all _ a ih => exact ih h (hs.lift _)

theorem Safe.openAt {t : Con (i :: V) k} {a : Con V i}
    (ht : Safe d t) (ha : Safe d a) (hi : i.order ≤ d) : Safe d (t.openAt a) := by
  apply ht.sub
  intro j x
  cases x with
  | top => exact ⟨ha,fun _ => hi⟩
  | old => exact ⟨True.intro,False.elim⟩

theorem open_height (t : Con (i :: V) k) (a : Con V i) :
    height (t.openAt a) ≤ height t + height a := by
  apply sub_height
  intro j x
  cases x with
  | top => exact Nat.le_refl _
  | old => exact Nat.zero_le _

private theorem double {x h : Nat} (h₀ : x ≤ 2 ^ h) :
    x + 1 ≤ 2 ^ (h+1) := by
  rw [Nat.pow_succ]
  have : 0 < 2 ^ h := Nat.pow_pos (by decide)
  omega

private theorem fork {x y h l : Nat} (hx : x ≤ 2 ^ h) (hy : y ≤ 2 ^ l) :
    max x y + 1 ≤ 2 ^ (max h l + 1) := by
  apply double
  exact Nat.max_le.mpr ⟨Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)),
    Nat.le_trans hy (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))⟩

private theorem contraction {x y h l : Nat} (hx : x + 1 ≤ 2 ^ h) (hy : y ≤ 2 ^ l) :
    x + y ≤ 2 ^ (max h l + 1) := by
  have e := Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (Nat.le_max_left h l))
  have f := Nat.le_trans hy (Nat.pow_le_pow_right (by decide) (Nat.le_max_right h l))
  rw [Nat.pow_succ]
  omega

private def contract (d : Nat) (f : Con V (.arr i k)) (x : Con V i) : Con V k :=
  if (Kind.arr i k).order ≤ d then .ap f x else
    match f with
    | .lam body => body.openAt x
    | _ => .ap f x

def pass (d : Nat) : {V : List Kind} → {k : Kind} → Con V k → Con V k
  | _, _, .var x => .var x
  | _, _, .ap f x => contract d (pass d f) (pass d x)
  | _, _, .lam a => .lam (pass d a)
  | _, _, .arr a b => .arr (pass d a) (pass d b)
  | _, _, .all j a => .all j (pass d a)

/-- A pass contracts redexes after processing their children. A newly exposed
abstraction at the root has order at most that of the last contracted redex. -/
theorem pass_spec (t : Con V k) (ht : Safe (d+1) t) :
    t.Conv (pass d t) ∧ Safe d (pass d t) ∧ height (pass d t) ≤ 2 ^ height t ∧
      (Head (pass d t) → Head t ∨ k.order ≤ d + 1) := by
  induction t with
  | var x => exact ⟨.refl _,trivial,Nat.zero_le _,Or.inl⟩
  | lam a ih =>
    obtain ⟨e,hu,h,_⟩ := ih ht
    exact ⟨.lam e,hu,double h,Or.inl⟩
  | all j a ih =>
    obtain ⟨e,hu,h,_⟩ := ih ht
    exact ⟨.all e,hu,double h,Or.inl⟩
  | arr a b ih jh =>
    obtain ⟨e,hs,h,_⟩ := ih ht.1
    obtain ⟨f,ht',g,_⟩ := jh ht.2
    exact ⟨.arr e f,⟨hs,ht'⟩,fork h g,Or.inl⟩
  | @ap V i k f x ih jh =>
    obtain ⟨e,hg,h,head⟩ := ih ht.1
    obtain ⟨s,hy,l,_⟩ := jh ht.2.1
    rw [pass]
    generalize pass d f = g at e hg h head ⊢
    unfold contract
    split
    · next stop => exact ⟨.ap e s,⟨hg,hy,fun _ => stop⟩,fork h l,Or.inl⟩
    cases g with
    | lam body =>
      have upper := (head trivial).elim ht.2.2 id
      obtain ⟨hi,hk⟩ := Nat.max_le.mp upper
      exact ⟨.trans (.ap e s) (.beta body _),
        Safe.openAt hg hy (Nat.le_of_succ_le_succ hi),
        Nat.le_trans (open_height body _) (contraction h l), fun _ => Or.inr hk⟩
    | _ => exact ⟨.ap e s,⟨hg,hy,False.elim⟩,fork h l,Or.inl⟩

theorem eliminate (t : Con V k) (ht : Safe (d+1) t) :
    ∃ u, t.Conv u ∧ Safe d u ∧ height u ≤ 2 ^ height t ∧
      (Head u → Head t ∨ k.order ≤ d + 1) :=
  ⟨pass d t,pass_spec t ht⟩

private def Covered : (k : Kind) → Dom k → Nat → Prop
  | .star, a, n => Nat.le a n
  | .arr i k, f, _ => f = zero (.arr i k)

private theorem zero_covered (k : Kind) (n : Nat) : Covered k (zero k) n := by
  cases k
  · exact Nat.zero_le n
  · rfl

private theorem no_star_head (t : Con V .star) : ¬ Head t := by
  cases t <;> exact id

private theorem eval_covered {t : Con V k} (h : Safe 0 t) (hn : ¬ Head t) :
    Covered k (eval t (zeros V)) (height t) := by
  induction t with
  | var x => exact zero_covered _ _
  | @ap V i k f a ih _ =>
    have no : ¬ Head f := fun e =>
      Nat.not_succ_le_zero _ (Nat.max_le.mp (h.2.2 e)).1
    have eq : eval f (zeros V) = zero (.arr i k) := ih h.1 no
    rw [eval,eq]
    exact zero_covered _ _
  | lam => exact (hn trivial).elim
  | arr a b _ jh =>
    have e : value b ≤ height b := jh h.2 (no_star_head b)
    exact Nat.succ_le_succ (Nat.le_trans e (Nat.le_max_right ..))
  | all j a ih =>
    rw [eval,bind_zeros]
    have e : value a ≤ height a := ih h (no_star_head a)
    exact Nat.le_succ_of_le e

theorem value_normal {A : Con V .star} (h : Safe 0 A) : value A ≤ height A :=
  eval_covered h (no_star_head A)

theorem tower_mono (r : Nat) {m n : Nat} (h : m ≤ n) : tower r m ≤ tower r n := by
  induction r with
  | zero => exact h
  | succ r ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_push (r n : Nat) : tower r (2 ^ n) = tower (r+1) n := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun k : Nat => 2 ^ k) ih

/-- One exponential per order, with no factor depending on arities. -/
theorem value_le_tower {A : Con V .star} (h : Safe d A) :
    value A ≤ tower d (height A) := by
  induction d generalizing A with
  | zero => exact value_normal h
  | succ d ih =>
    obtain ⟨u,e,hu,l,_⟩ := eliminate A h
    rw [value_conv e, ← tower_push]
    exact Nat.le_trans (ih hu) (tower_mono _ l)

theorem sub_bound (s : KSub V W) : ∃ n, ∀ ⦃k⦄ (x : KVar V k), height (s x) ≤ n := by
  induction V with
  | nil => exact ⟨0,fun _ x => nomatch x⟩
  | cons a V ih =>
    obtain ⟨n,h⟩ := ih (fun ⦃_⦄ x => s (.old x))
    refine ⟨max (height (s .top)) n, ?_⟩
    intro j x
    cases x with
    | top => exact Nat.le_max_left _ _
    | old y => exact Nat.le_trans (h y) (Nat.le_max_right ..)

theorem iterate_height (t : Con V k) {s : KSub V V}
    (h : ∀ ⦃j⦄ (x : KVar V j), height (s x) ≤ d) (n : Nat) :
    height (iterate s n t) ≤ height t + d * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ,Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans (sub_height _ _ h) (Nat.add_le_add_right ih d)

end FomegaCollapse.Spine
