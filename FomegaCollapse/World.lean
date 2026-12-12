import Std

/-! Partial injections between countable coordinate lists. The two endpoints
represent the binary constructor projections. -/

namespace FomegaCollapse

structure Dim where
  toFun : Nat → Bool ⊕ Nat
  inj : ∀ {i j k}, toFun i = .inr k → toFun j = .inr k → i = j

instance : CoeFun Dim (fun _ => Nat → Bool ⊕ Nat) := ⟨Dim.toFun⟩

namespace Dim

@[ext] theorem ext {u v : Dim} (h : ∀ i, u i = v i) : u = v := by
  cases u
  cases v
  congr
  exact funext h

def id : Dim := ⟨Sum.inr, by simp⟩

@[simp] theorem id_apply (i : Nat) : id i = .inr i := rfl

def act (v : Dim) : Bool ⊕ Nat → Bool ⊕ Nat
  | .inl i => .inl i
  | .inr n => v n

@[simp] theorem act_inl (v : Dim) (i : Bool) : v.act (.inl i) = .inl i := rfl
@[simp] theorem act_inr (v : Dim) (n : Nat) : v.act (.inr n) = v n := rfl

def comp (u v : Dim) : Dim where
  toFun n := v.act (u n)
  inj := by
    intro i j k hi hj
    cases h : u i <;> simp [h] at hi
    cases h' : u j <;> simp [h'] at hj
    exact u.inj h ((v.inj hj hi) ▸ h')

infixl:80 " ≫ᵈ " => FomegaCollapse.Dim.comp

theorem comp_apply (u v : Dim) (i : Nat) : (u ≫ᵈ v) i = v.act (u i) := rfl

theorem comp_inl {u : Dim} {i : Nat} {b : Bool} (h : u i = .inl b) (v : Dim) :
    (u ≫ᵈ v) i = .inl b := by rw [comp_apply, h, act_inl]

theorem comp_inr {u : Dim} {i j : Nat} (h : u i = .inr j) (v : Dim) :
    (u ≫ᵈ v) i = v j := by rw [comp_apply, h, act_inr]

@[simp] theorem act_id (i : Bool ⊕ Nat) : id.act i = i := by cases i <;> rfl

@[simp] theorem id_comp (u : Dim) : id ≫ᵈ u = u := by ext; rfl
@[simp] theorem comp_id (u : Dim) : u ≫ᵈ id = u := by ext; exact act_id _

theorem act_comp (u v : Dim) (i : Bool ⊕ Nat) :
    (u ≫ᵈ v).act i = v.act (u.act i) := by cases i <;> rfl

theorem comp_assoc (u v w : Dim) : (u ≫ᵈ v) ≫ᵈ w = u ≫ᵈ (v ≫ᵈ w) := by
  ext
  exact (act_comp _ _ _).symm

theorem parity (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact .inl ⟨n / 2, by omega⟩
  · exact .inr ⟨n / 2, by omega⟩

def wk : Dim := ⟨fun n => .inr (2 * n), by simp; intros; omega⟩

@[simp] theorem wk_apply (n : Nat) : wk n = .inr (2 * n) := rfl

private def liftFn (u : Dim) (n : Nat) : Bool ⊕ Nat :=
  if n % 2 = 0 then wk.act (u (n / 2)) else .inr n

private theorem liftFn_even (u : Dim) (n : Nat) :
    liftFn u (2 * n) = wk.act (u n) := by simp [liftFn]
private theorem liftFn_odd (u : Dim) (n : Nat) :
    liftFn u (2 * n + 1) = .inr (2 * n + 1) := by
  simp [liftFn, show (2 * n + 1) % 2 = 1 by omega]

def lift (u : Dim) : Dim where
  toFun := liftFn u
  inj := by
    intro i j k hi hj
    rcases parity i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases parity j with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
      simp only [liftFn_even, liftFn_odd, Sum.inr.injEq] at hi hj
    · cases h : u a <;> simp [h] at hi
      cases g : u b <;> simp [g] at hj
      rename_i a' b'
      have : a' = b' := by omega
      subst b'
      rw [u.inj h g]
    · cases h : u a <;> simp [h] at hi <;> omega
    · cases g : u b <;> simp [g] at hj <;> omega
    · omega

@[simp] theorem lift_even (u : Dim) (n : Nat) :
    lift u (2 * n) = wk.act (u n) := liftFn_even u n
@[simp] theorem lift_odd (u : Dim) (n : Nat) :
    lift u (2 * n + 1) = .inr (2 * n + 1) := liftFn_odd u n

@[simp] theorem lift_id : lift id = id := by
  ext i
  rcases parity i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> simp

theorem wk_lift (u : Dim) : wk ≫ᵈ lift u = u ≫ᵈ wk := by
  ext i
  exact lift_even u i

theorem lift_comp (u v : Dim) : lift (u ≫ᵈ v) = lift u ≫ᵈ lift v := by
  ext i
  rcases parity i with ⟨a,rfl⟩|⟨a,rfl⟩
  · cases h : u a <;> simp [comp_apply, h]
  · simp [comp_apply]

/-! Recode two successive private lists as one list. -/

def hideIdx (n : Nat) : Nat :=
  if n % 4 = 0 then n / 2 else if n % 2 = 0 then n - 1 else 2 * n + 1

def unhideIdx (n : Nat) : Nat :=
  if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2

@[simp] theorem unhideIdx_hideIdx (n : Nat) : unhideIdx (hideIdx n) = n := by
  unfold unhideIdx hideIdx
  (repeat' split) <;> omega

@[simp] theorem hideIdx_unhideIdx (n : Nat) : hideIdx (unhideIdx n) = n := by
  unfold unhideIdx hideIdx
  (repeat' split) <;> omega

def hide : Dim where
  toFun i := .inr (hideIdx i)
  inj := by
    intro i j k hi hj
    simpa using congrArg unhideIdx (Sum.inr.inj (hi.trans hj.symm))

def unhide : Dim where
  toFun i := .inr (unhideIdx i)
  inj := by
    intro i j k hi hj
    simpa using congrArg hideIdx (Sum.inr.inj (hi.trans hj.symm))

theorem hide_apply (i : Nat) : hide i = .inr (hideIdx i) := rfl
theorem unhide_apply (i : Nat) : unhide i = .inr (unhideIdx i) := rfl

@[simp] theorem hide_even_even (n : Nat) : hide (2 * (2 * n)) = .inr (2 * n) := by
  rw [hide_apply]; congr 1; unfold hideIdx; (repeat' split) <;> omega
@[simp] theorem hide_even_odd (n : Nat) : hide (2 * (2 * n + 1)) = .inr (4 * n + 1) := by
  rw [hide_apply]; congr 1; unfold hideIdx; (repeat' split) <;> omega
@[simp] theorem hide_odd (n : Nat) : hide (2 * n + 1) = .inr (4 * n + 3) := by
  rw [hide_apply]; congr 1; unfold hideIdx; (repeat' split) <;> omega

@[simp] theorem unhide_even (n : Nat) : unhide (2 * n) = .inr (2 * (2 * n)) := by
  rw [unhide_apply]; congr 1; unfold unhideIdx; (repeat' split) <;> omega
@[simp] theorem unhide_odd_even (n : Nat) : unhide (4 * n + 1) = .inr (2 * (2 * n + 1)) := by
  rw [unhide_apply]; congr 1; unfold unhideIdx; (repeat' split) <;> omega
@[simp] theorem unhide_odd_odd (n : Nat) : unhide (4 * n + 3) = .inr (2 * n + 1) := by
  rw [unhide_apply]; congr 1; unfold unhideIdx; (repeat' split) <;> omega

@[simp] theorem hide_unhide : hide ≫ᵈ unhide = id := by
  ext; simp [comp_apply, hide_apply, unhide_apply]

@[simp] theorem unhide_hide : unhide ≫ᵈ hide = id := by
  ext; simp [comp_apply, hide_apply, unhide_apply]

@[simp] theorem wk_wk_hide : wk ≫ᵈ wk ≫ᵈ hide = wk := by
  ext; simp [comp_apply]

theorem wk_unhide : wk ≫ᵈ unhide = wk ≫ᵈ wk := by
  ext; simp [comp_apply]

theorem lift_lift_hide (v : Dim) : lift (lift v) ≫ᵈ hide = hide ≫ᵈ lift v := by
  ext n
  rcases parity n with ⟨a,rfl⟩|⟨a,rfl⟩
  · rcases parity a with ⟨b,rfl⟩|⟨b,rfl⟩
    · cases h : v b <;> simp [comp_apply, h]
    · simp [comp_apply]
      rw [show 4*b+1 = 2*(2*b)+1 by omega, lift_odd]
  · simp [comp_apply]
    rw [show 4*a+3 = 2*(2*a+1)+1 by omega, lift_odd]

theorem lift_unhide (v : Dim) : lift v ≫ᵈ unhide = unhide ≫ᵈ lift (lift v) := by
  calc
    _ = unhide ≫ᵈ (hide ≫ᵈ lift v) ≫ᵈ unhide := by
      rw [← comp_assoc, unhide_hide, id_comp]
    _ = _ := by rw [← lift_lift_hide]; simp [comp_assoc]

/-! Reserve the first private coordinate for a choice between two tests. -/

def addSlot : Dim where
  toFun n := if n % 2 = 0 then .inr n else .inr (n + 2)
  inj := by
    intro i j k hi hj
    split at hi <;> split at hj <;> simp only [Sum.inr.injEq] at hi hj <;> omega

def cutSlot (b : Bool) : Dim where
  toFun n := if n % 2 = 0 then .inr n else if n = 1 then .inl b else .inr (n - 2)
  inj := by
    intro i j k hi hj
    repeat' first | split at hi | split at hj
    all_goals simp_all only [Sum.inr.injEq, reduceCtorEq] <;> omega

@[simp] theorem addSlot_even (n : Nat) : addSlot (2 * n) = .inr (2 * n) := by
  simp [addSlot]
@[simp] theorem addSlot_odd (n : Nat) : addSlot (2 * n + 1) = .inr (2 * n + 3) := by
  simp [addSlot, show (2*n+1)%2 = 1 by omega]

@[simp] theorem cutSlot_even (b : Bool) (n : Nat) : cutSlot b (2 * n) = .inr (2 * n) := by
  simp [cutSlot]
@[simp] theorem cutSlot_one (b : Bool) : cutSlot b 1 = .inl b := rfl
@[simp] theorem cutSlot_odd (b : Bool) (n : Nat) : cutSlot b (2 * n + 3) = .inr (2 * n + 1) := by
  change (if _ then _ else _) = _
  (repeat' split) <;> first | rfl | omega

@[simp] theorem addSlot_cutSlot (b : Bool) : addSlot ≫ᵈ cutSlot b = id := by
  ext i
  rcases parity i with ⟨n,rfl⟩|⟨n,rfl⟩ <;> simp [comp_apply]

@[simp] theorem wk_addSlot : wk ≫ᵈ addSlot = wk := by ext; simp [comp_apply]
@[simp] theorem wk_cutSlot (b : Bool) : wk ≫ᵈ cutSlot b = wk := by ext; simp [comp_apply]

theorem lift_addSlot (v : Dim) : lift v ≫ᵈ addSlot = addSlot ≫ᵈ lift v := by
  ext i
  rcases parity i with ⟨n,rfl⟩|⟨n,rfl⟩
  · cases h : v n <;> simp [comp_apply, h]
  · simp [comp_apply]
    rw [show 2*n+3=2*(n+1)+1 by omega, lift_odd]

theorem lift_cutSlot (v : Dim) (b : Bool) : lift v ≫ᵈ cutSlot b = cutSlot b ≫ᵈ lift v := by
  ext i
  rcases parity i with ⟨n,rfl⟩|⟨n,rfl⟩
  · cases h : v n <;> simp [comp_apply, h]
  · cases n with
    | zero => rw [comp_apply, lift_odd, act_inr, comp_apply]; rfl
    | succ n =>
      change ((lift v ≫ᵈ cutSlot b) (2*n+3)) = _
      rw [comp_apply, show 2*n+3=2*(n+1)+1 by omega, lift_odd, act_inr, comp_apply,
          show 2*(n+1)+1=2*n+3 by omega, cutSlot_odd, act_inr, lift_odd]

/-! Remove one coordinate. The remaining coordinates keep their order. -/

def skip (c n : Nat) : Nat := if n < c then n else n + 1

@[simp] theorem skip_ne (c n : Nat) : skip c n ≠ c := by
  unfold skip; split <;> omega

@[simp] theorem skip_inj (c i j : Nat) : skip c i = skip c j ↔ i = j := by
  unfold skip
  (repeat' split) <;> omega

theorem eq_or_skip (c n : Nat) : n = c ∨ ∃ i, n = skip c i := by
  by_cases h : n < c
  · exact .inr ⟨n, by simp [skip, h]⟩
  by_cases e : n = c
  · exact .inl e
  exact .inr ⟨n-1, by unfold skip; split <;> omega⟩

def ins (c : Nat) : Dim := ⟨fun n => .inr (skip c n), by simp⟩

@[simp] theorem ins_apply (c n : Nat) : ins c n = .inr (skip c n) := rfl

def face (c : Nat) (i : Bool) : Dim where
  toFun n := if n = c then .inl i else .inr (if n < c then n else n - 1)
  inj := by
    intro a b k ha hb
    split at ha <;> split at hb <;> simp only [Sum.inr.injEq, reduceCtorEq] at ha hb
    split at ha <;> split at hb <;> omega

theorem face_apply (c : Nat) (i : Bool) (n : Nat) :
    face c i n = if n = c then .inl i else .inr (if n < c then n else n - 1) := rfl

@[simp] theorem face_self (c : Nat) (i : Bool) : face c i c = .inl i := by
  simp [face_apply]

@[simp] theorem face_skip (c : Nat) (i : Bool) (n : Nat) :
    face c i (skip c n) = .inr n := by
  simp only [face_apply, skip_ne, ite_false, Sum.inr.injEq]
  unfold skip
  (repeat' split) <;> omega

@[simp] theorem ins_face (c : Nat) (i : Bool) : ins c ≫ᵈ face c i = id := by
  ext n; simp [comp_apply]

theorem ext_at (c : Nat) {u v : Dim} (hc : u c = v c)
    (hs : ∀ n, u (skip c n) = v (skip c n)) : u = v := by
  ext n
  rcases eq_or_skip c n with rfl | ⟨n,rfl⟩
  · exact hc
  · exact hs n

theorem face_factor {v : Dim} {c : Nat} {i : Bool} (h : v c = .inl i) :
    face c i ≫ᵈ (ins c ≫ᵈ v) = v := by
  apply ext_at c <;> simp [comp_apply, h]

theorem face_ins_of_ne (c : Nat) (i : Bool) {n : Nat} (h : n ≠ c) :
    (face c i ≫ᵈ ins c) n = .inr n := by
  rcases eq_or_skip c n with e | ⟨n,rfl⟩
  · exact (h e).elim
  · simp [comp_apply]

/-- Delete matching coordinates. The endpoint in this definition is never used
when the deleted coordinate has the indicated image. -/
def cut (v : Dim) (c d : Nat) : Dim := ins c ≫ᵈ v ≫ᵈ face d false

theorem cut_ins {v : Dim} {c d : Nat} (h : v c = .inr d) :
    cut v c d ≫ᵈ ins d = ins c ≫ᵈ v := by
  ext n
  rw [cut, comp_assoc]
  cases e : (ins c ≫ᵈ v) n with
  | inl i => rw [comp_inl e]
  | inr k =>
    rw [comp_inr e]
    apply face_ins_of_ne
    rintro rfl
    have he : v (skip c n) = .inr k := e
    exact skip_ne c n (v.inj he h)

theorem face_cut {v : Dim} {c d : Nat} (h : v c = .inr d) (i : Bool) :
    face c i ≫ᵈ cut v c d = v ≫ᵈ face d i := by
  apply ext_at c
  · simp [comp_apply, h]
  · intro n
    have e : v (skip c n) = (cut v c d ≫ᵈ ins d) n := by
      rw [cut_ins h]; rfl
    rw [comp_inr (face_skip c i n), comp_apply v, e]
    change _ = ((cut v c d ≫ᵈ ins d) ≫ᵈ face d i) n
    rw [comp_assoc, ins_face, comp_id]

@[simp] theorem cut_id (c : Nat) : cut id c c = id := by simp [cut]

theorem cut_comp {u v : Dim} {c d e : Nat} (hu : u c = .inr d) (_hv : v d = .inr e) :
    cut (u ≫ᵈ v) c e = cut u c d ≫ᵈ cut v d e := by
  unfold cut
  rw [← comp_assoc, ← comp_assoc, ← comp_assoc]
  change _ = (cut u c d ≫ᵈ ins d) ≫ᵈ v ≫ᵈ face e false
  rw [cut_ins hu]

theorem cancel_ins (c : Nat) {u v : Dim} (h : u ≫ᵈ ins c = v ≫ᵈ ins c) : u = v := by
  simpa [comp_assoc] using congrArg (fun w => w ≫ᵈ face c false) h

theorem omit_ins {u : Dim} {c : Nat} (h : ∀ n, u n ≠ .inr c) (i : Bool) :
    u ≫ᵈ face c i ≫ᵈ ins c = u := by
  rw [comp_assoc]
  ext n
  cases e : u n with
  | inl b => exact comp_inl e _
  | inr m =>
    rw [comp_inr e]
    exact face_ins_of_ne _ _ (fun a => h n (a ▸ e))

theorem lift_inr {v : Dim} {c d : Nat} (h : v c = .inr d) :
    lift v (2*c) = .inr (2*d) := by simp [h]

theorem lift_inl {v : Dim} {c : Nat} {b : Bool} (h : v c = .inl b) :
    lift v (2*c) = .inl b := by simp [h]

/-- From an externally deleted coordinate followed by a private block,
to the corresponding face of the extended world. -/
def liftSlot (c : Nat) : Dim := lift (ins c) ≫ᵈ face (2*c) false

@[simp] theorem liftSlot_ins (c : Nat) :
    liftSlot c ≫ᵈ ins (2*c) = lift (ins c) := by
  apply omit_ins
  intro n
  rcases parity n with ⟨k,rfl⟩|⟨k,rfl⟩
  · simp only [lift_even, ins_apply, act_inr, wk_apply, ne_eq, Sum.inr.injEq]
    have := skip_ne c k
    omega
  · simp only [lift_odd, ne_eq, Sum.inr.injEq]
    omega

theorem liftSlot_factor (c : Nat) (i : Bool) :
    lift (face c i) ≫ᵈ liftSlot c = face (2*c) i := by
  apply ext_at (2*c)
  · simp [comp_apply]
  · intro n
    let k := ins (2*c) ≫ᵈ lift (face c i)
    have h : k ≫ᵈ lift (ins c) = ins (2*c) := by
      dsimp [k]
      rw [comp_assoc, ← lift_comp]
      ext m
      rw [comp_inr (ins_apply ..), ins_apply]
      generalize e : skip (2*c) m = j
      have h : j ≠ 2*c := e ▸ skip_ne _ _
      rcases parity j with ⟨l,rfl⟩|⟨l,rfl⟩
      · rw [lift_even, face_ins_of_ne c i (by omega)]; rfl
      · exact lift_odd _ _
    change (k ≫ᵈ liftSlot c) n = _
    rw [liftSlot, ← comp_assoc, h, ins_face, id_apply, face_skip]

theorem wk_liftSlot (c : Nat) : wk ≫ᵈ liftSlot c = cut wk c (2*c) := by
  apply cancel_ins (2*c)
  rw [comp_assoc, liftSlot_ins, wk_lift, cut_ins (wk_apply c)]

theorem liftSlot_cut {v : Dim} {c d : Nat} (h : v c = .inr d) :
    liftSlot c ≫ᵈ cut (lift v) (2*c) (2*d) = lift (cut v c d) ≫ᵈ liftSlot d := by
  apply cancel_ins (2*d)
  rw [comp_assoc, cut_ins (lift_inr h), ← comp_assoc, liftSlot_ins,
    comp_assoc, liftSlot_ins, ← lift_comp, ← lift_comp, cut_ins h]

def oneSlot : Dim := addSlot ≫ᵈ face 1 false

@[simp] theorem oneSlot_ins : oneSlot ≫ᵈ ins 1 = addSlot := by
  apply omit_ins
  intro n
  rcases parity n with ⟨k,rfl⟩|⟨k,rfl⟩ <;>
    simp only [addSlot_even, addSlot_odd, ne_eq, Sum.inr.injEq] <;> omega

@[simp] theorem lift_one (v : Dim) : lift v 1 = .inr 1 := lift_odd v 0

theorem oneSlot_cut (v : Dim) :
    oneSlot ≫ᵈ cut (lift v) 1 1 = lift v ≫ᵈ oneSlot := by
  apply cancel_ins 1
  rw [comp_assoc, cut_ins (lift_one v), ← comp_assoc, oneSlot_ins,
    comp_assoc, oneSlot_ins, lift_addSlot]

theorem oneSlot_factor (i : Bool) : cutSlot i ≫ᵈ oneSlot = face 1 i := by
  apply ext_at 1
  · simp [comp_apply]
  · intro n
    rw [comp_apply, face_skip]
    generalize e : skip 1 n = m
    have h : m ≠ 1 := e ▸ skip_ne 1 n
    rcases parity m with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [cutSlot_even, act_inr, oneSlot, comp_inr (addSlot_even k)]
      rw [← e, face_skip]
    · cases k with
      | zero => exact (h rfl).elim
      | succ k =>
        rw [show 2*(k+1)+1=2*k+3 by omega] at e ⊢
        rw [cutSlot_odd, act_inr, oneSlot, comp_inr (addSlot_odd k), ← e, face_skip]

theorem wk_oneSlot : wk ≫ᵈ oneSlot = wk ≫ᵈ face 1 false := by
  rw [oneSlot, ← comp_assoc, wk_addSlot]

def unliftSlot (c : Nat) : Dim := ins (2*c) ≫ᵈ lift (face c false)
def unoneSlot : Dim := ins 1 ≫ᵈ cutSlot false

@[simp] theorem liftSlot_unliftSlot (c : Nat) : liftSlot c ≫ᵈ unliftSlot c = id := by
  rw [unliftSlot, ← comp_assoc, liftSlot_ins, ← lift_comp, ins_face, lift_id]

@[simp] theorem unliftSlot_liftSlot (c : Nat) : unliftSlot c ≫ᵈ liftSlot c = id := by
  rw [unliftSlot, comp_assoc, liftSlot_factor, ins_face]

@[simp] theorem oneSlot_unoneSlot : oneSlot ≫ᵈ unoneSlot = id := by
  rw [unoneSlot, ← comp_assoc, oneSlot_ins, addSlot_cutSlot]

@[simp] theorem unoneSlot_oneSlot : unoneSlot ≫ᵈ oneSlot = id := by
  rw [unoneSlot, comp_assoc, oneSlot_factor, ins_face]

theorem face_unliftSlot (c : Nat) (i : Bool) :
    face (2*c) i ≫ᵈ unliftSlot c = lift (face c i) := by
  rw [← liftSlot_factor, comp_assoc, liftSlot_unliftSlot, comp_id]

theorem face_unoneSlot (i : Bool) : face 1 i ≫ᵈ unoneSlot = cutSlot i := by
  rw [← oneSlot_factor, comp_assoc, oneSlot_unoneSlot, comp_id]

theorem wk_face_liftSlot (c : Nat) (i : Bool) :
    wk ≫ᵈ face (2*c) i = face c i ≫ᵈ wk ≫ᵈ liftSlot c := by
  rw [comp_assoc, wk_liftSlot, face_cut (wk_apply c)]

theorem wk_face_oneSlot (i : Bool) : wk ≫ᵈ face 1 i = wk ≫ᵈ oneSlot := by
  rw [← oneSlot_factor, ← comp_assoc, wk_cutSlot]

end Dim
end FomegaCollapse
