import FomegaCollapse.TargetEnv

namespace FomegaCollapse.Target
variable {V W : World}

abbrev Family := ∀ ⦃V : World⦄, Env V → Ty V

/-- Introduce the first k private slots, starting from the largest index. -/
def bindBlock (F : Family) : Nat → Family
  | 0, _, e => F e
  | k+1, _, e => .all 2 (bindBlock F k (e.push k))

def eval (k : Nat) : Tree → Family
  | .base, _, e => .app e.base Fin.elim0
  | .sel c l r, _, e => Pick.build (e.atPos c) (eval k l e) (eval k r e)
  | .arr a b, _, e => .arr (eval k a e) (eval k b e)
  | .blk t, _, e => bindBlock (eval k t) k e.start

def Natural (F : Family) : Prop :=
  ∀ ⦃V W : World⦄ ⦃s : Sub V W⦄ ⦃e : Env V⦄ ⦃f : Env W⦄,
    Env.Rel s e f → (F e).sub s = F f

theorem bindBlock_natural {F : Family} (h : Natural F) (k : Nat) :
    Natural (bindBlock F k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro V W s e f hr
    simp only [bindBlock, Ty.sub, ih (hr.push k)]

theorem eval_natural (k : Nat) (t : Tree) : Natural (eval k t) := by
  induction t with
  | base =>
    intro V W s e f h
    simp only [eval, Ty.sub, h.1, Tpl.atom_run]
    congr 1
    funext i
    exact Fin.elim0 i
  | sel c l r ih jh =>
    intro V W s e f h
    simp only [eval]
    rw [(h.2 c).build, ih h, jh h]
  | arr a b ih jh =>
    intro V W s e f h
    simp only [eval, Ty.sub, ih h, jh h]
  | blk t ih =>
    intro V W s e f h
    exact bindBlock_natural ih k h.start

theorem eval_ren (k : Nat) (t : Tree) (e : Env V) (r : Ren V W) :
    (eval k t e).ren r = eval k t (e.ren r) := by
  let s : Sub V W := fun ⦃_⦄ x => Tpl.atom (r x)
  have h : Env.Rel s e (e.ren r) := by
    refine ⟨rfl, fun i => ?_⟩
    simp only [Env.ren]
    cases e.atPos i <;> rfl
  have hx := Ty.ren_sub Sub.identity s (fun ⦃_⦄ x => x) r
    (by intro i x; exact Tpl.atom_ren _ _) (eval k t e)
  rw [Ty.sub_id, Ty.ren_id] at hx
  exact hx.trans (eval_natural k t h)

theorem Env.start_pre (u : Dim) (e : Env V) :
    e.start.pre u.lift = (e.pre u).start := by
  simp only [Env.pre, Env.start]
  congr 1
  funext i
  rcases Dim.parity i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases h : u n <;> simp [h, Env.lookup]
  · simp [Env.lookup, show (2*n+1)%2 = 1 by omega]

theorem Env.push_pre (u : Dim) (e : Env V) (j : Nat) :
    (e.push j).pre u.lift = (e.pre u.lift).push j := by
  simp only [Env.pre, Env.push]
  congr 1
  funext i
  rcases Dim.parity i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases h : u n with
    | inl b => simp [h, Env.lookup, Pick.ren, show 2*n ≠ 2*j+1 by omega]
    | inr m => simp [h, Env.lookup, show 2*n ≠ 2*j+1 by omega, show 2*m ≠ 2*j+1 by omega]
  · simp [Env.lookup]

theorem bindBlock_pre {F G : Family} (u : Dim)
    (h : ∀ ⦃V : World⦄ (e : Env V), F e = G (e.pre u.lift))
    (k : Nat) (e : Env V) :
    bindBlock F k e = bindBlock G k (e.pre u.lift) := by
  induction k generalizing V with
  | zero => exact h e
  | succ k ih =>
    rw [bindBlock, bindBlock, ih, Env.push_pre]

theorem eval_act (k : Nat) (t : Tree) (u : Dim) (e : Env V) :
    eval k (t.act u) e = eval k t (e.pre u) := by
  induction t generalizing u V with
  | base => rfl
  | sel c l r ih jh =>
    rw [Tree.act_sel, eval, show (e.pre u).atPos c = e.lookup (u c) from rfl]
    cases u c with
    | inl b =>
      cases b <;> simp only [Tree.choose, Env.lookup, Pick.build] <;> first | apply ih | apply jh
    | inr d =>
      simp only [Tree.choose, Env.lookup, eval, ih, jh]
  | arr a b ih jh => simp only [Tree.act_arr, eval, ih, jh]
  | blk t ih =>
    simp only [Tree.act_blk, eval]
    rw [bindBlock_pre (G := eval k t) u (fun ⦃_⦄ e => ih u.lift e), Env.start_pre]

def support : Tree → Nat
  | .base => 0
  | .sel c l r => max (c+1) (max (support l) (support r))
  | .arr a b => max (support a) (support b)
  | .blk t => support t

def Env.Agree (e f : Env V) (d : Nat) : Prop :=
  e.base = f.base ∧ ∀ i, i < d → e.atPos i = f.atPos i

theorem Env.Agree.mono {e f : Env V} {d D : Nat} (h : Env.Agree e f D) (hd : d ≤ D) :
    Env.Agree e f d :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem Env.Agree.push {e f : Env V} {d : Nat} (h : Env.Agree e f d) (i : Nat) :
    Env.Agree (e.push i) (f.push i) d := by
  unfold Env.Agree
  simp only [Env.push, h.1, true_and]
  intro j hj
  rw [h.2 j hj]

theorem Env.Agree.start {e f : Env V} {d : Nat} (h : Env.Agree e f d) :
    Env.Agree e.start f.start d := by
  refine ⟨h.1, fun i hi => ?_⟩
  simp only [Env.start, h.2 (i/2) (by omega)]

theorem bindBlock_agree {F : Family} {d : Nat}
    (h : ∀ ⦃V : World⦄ ⦃e f : Env V⦄, Env.Agree e f d → F e = F f)
    (k : Nat) {e f : Env V} (he : Env.Agree e f d) :
    bindBlock F k e = bindBlock F k f := by
  induction k generalizing V with
  | zero => exact h he
  | succ k ih => simp only [bindBlock, ih (he.push k)]

theorem eval_agree (k : Nat) (t : Tree) {e f : Env V} (h : Env.Agree e f (support t)) :
    eval k t e = eval k t f := by
  induction t generalizing V with
  | base => simp only [eval, h.1]
  | sel c l r ih jh =>
    simp only [support] at h
    simp only [eval, h.2 c (by omega), ih (h.mono (by omega)), jh (h.mono (by omega))]
  | arr a b ih jh =>
    simp only [support] at h
    simp only [eval, ih (h.mono (by omega)), jh (h.mono (by omega))]
  | blk t ih =>
    exact bindBlock_agree (F := eval k t) (fun ⦃_ _ _⦄ h => ih h) k h.start

end FomegaCollapse.Target
