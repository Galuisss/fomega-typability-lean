import FomegaCollapse.Target
import FomegaCollapse.Witness

/-! A selector-only derivation for the left-associated term D D K. -/
namespace FomegaCollapse.TwoExample
open Target

variable {W W' : World}
private abbrev Fresh (W : World) := Next W 2
abbrev left : Pick W := .inl false
abbrev right : Pick W := .inl true
private abbrev newest : Pick (Fresh W) := .inr .top
private abbrev up (c : Pick W) : Pick (Fresh W) := Pick.ren Ren.wk c

def L (b : W 0) (a : Ty W) := Ty.arr (Ty.app b Fin.elim0) a

def R (b : W 0) (r : Pick W) :=
  Pick.build r (.app b Fin.elim0) (L b (L b (.app b Fin.elim0)))

def U₀ (b : W 0) (r s : Pick W) := Pick.build r (R b s) (L b (R b s))
def U₁ (b : W 0) (r _s : Pick W) := R b r

def U (b : W 0) (c r s : Pick W) := Pick.build c (U₀ b r s) (U₁ b r s)
def V (b : W 0) (c r s : Pick W) :=
  Pick.build c (L b (U₀ b r s)) (L b (L b (U₁ b r s)))

def row (y : Bool) (b : W 0) (c r s : Pick W) : Ty W :=
  if y then .arr (U b c left r) (V b c right r) else .arr (U b c r s) (V b c r s)

def block (y : Bool) (b : W 0) (c : Pick W) : Ty W :=
  .all 2 (.all 2 (row y (.old (.old b)) (up (up c)) (up newest) newest))

abbrev X (b : W 0) (c : Pick W) := block false b c
abbrev Y (b : W 0) (c : Pick W) := block true b c

theorem middle (b : W 0) (c r : Pick W) : V b c left r = U b c right r := rfl

theorem overlap (b : W 0) : Y b left = X b right := rfl

private theorem binary_app {l r : Ty W} (p : Pick W) (hl : Binary l) (hr : Binary r) :
    Binary (Pick.build p l r) := by
  cases p with
  | inl e => cases e; exact hl; exact hr
  | inr c =>
    refine ⟨.inr rfl, fun i => ?_⟩
    change Binary (if i = 0 then l else r)
    split; exact hl; exact hr

private theorem binary_base (b : W 0) : Binary (.app b Fin.elim0) :=
  ⟨.inl rfl, fun i => Fin.elim0 i⟩

private theorem binary_row (y : Bool) (b : W 0) (c r s : Pick W) :
    Binary (row y b c r s) := by
  have h := binary_base b
  have hR (r : Pick W) : Binary (R b r) := binary_app r h ⟨h,h,h⟩
  have h₀ (r s : Pick W) : Binary (U₀ b r s) :=
    binary_app r (hR s) ⟨h,hR s⟩
  have hU (r s : Pick W) : Binary (U b c r s) := binary_app c (h₀ r s) (hR r)
  have hV (r s : Pick W) : Binary (V b c r s) :=
    binary_app c ⟨h,h₀ r s⟩ ⟨h,h,hR r⟩
  cases y <;> exact ⟨hU _ _, hV _ _⟩

private theorem binary_block (y : Bool) (b : W 0) (c : Pick W) :
    Binary (block y b c) := ⟨rfl,rfl,binary_row ..⟩

private theorem row_sub (y : Bool) {b : W 0} {b' : W' 0} {c r s : Pick W} {c' r' s' : Pick W'}
    {σ : Sub W W'} (hb : σ b = Tpl.atom b') (hc : Pick.Rel σ c c')
    (hr : Pick.Rel σ r r') (hs : Pick.Rel σ s s') :
    (row y b c r s).sub σ = row y b' c' r' s' := by
  have base : (Ty.app b Fin.elim0).sub σ = Ty.app b' Fin.elim0 := by
    rw [Ty.sub, hb, Tpl.atom_run]
    congr 1
    funext i
    exact Fin.elim0 i
  have arr (a d : Ty W) : (Ty.arr a d).sub σ = Ty.arr (a.sub σ) (d.sub σ) := rfl
  have hL (a : Ty W) : (L b a).sub σ = L b' (a.sub σ) := by rw [L, Ty.sub, base]; rfl
  have h₀ : Pick.Rel σ left left := rfl
  have h₁ : Pick.Rel σ right right := rfl
  cases y <;> simp only [row, Bool.false_eq_true, ↓reduceIte, U, V, U₀, U₁, R,
    arr, hc.build, hr.build, hs.build, h₀.build, h₁.build, hL, base]

private theorem old {b : W 0} {b' : W' 0} {σ : Sub W W'} (h : σ b = Tpl.atom b') :
    Sub.lift σ 2 (.old b) = Tpl.atom (.old b') := by
  simp only [Sub.lift, h, Tpl.atom_ren]; rfl

private theorem block_sub (y : Bool) {b : W 0} {b' : W' 0} {c : Pick W} {c' : Pick W'}
    {σ : Sub W W'} (hb : σ b = Tpl.atom b') (hc : Pick.Rel σ c c') :
    (block y b c).sub σ = block y b' c' := by
  rw [block, block, Ty.sub, Ty.sub]
  congr 2
  exact row_sub y (old (old hb)) hc.wk.wk (Pick.Rel.wk (show Pick.Rel (Sub.lift σ 2)
    newest newest from rfl)) rfl

private theorem up_rel (c r : Pick W) :
    Pick.Rel (Sub.openAt (Pick.tpl r)) (up c) c := by cases c <;> rfl

private theorem block_ren (y : Bool) (b : W 0) (c : Pick W) (ρ : Ren W W') :
    (block y b c).ren ρ = block y (ρ b) (Pick.ren ρ c) := by
  let σ : Sub W W' := fun ⦃_⦄ a => Tpl.atom (ρ a)
  have h : Pick.Rel σ c (Pick.ren ρ c) := by cases c <;> rfl
  have e := Ty.ren_sub Sub.identity σ (fun ⦃_⦄ x => x) ρ
    (by intro n x; exact Tpl.atom_ren _ _) (block y b c)
  rw [Ty.sub_id, Ty.ren_id] at e
  exact e.trans (block_sub _ rfl h)

private theorem useX {b : W 0} {c : Pick W} {Γ : Ctx W} {f : Tm}
    (hf : Mini Γ f (X b c)) (r s : Pick W) :
    Mini Γ f (.arr (U b c r s) (V b c r s)) := by
  have hb : Sub.openAt (Pick.tpl r) (.old b) = Tpl.atom b := rfl
  have hc := up_rel c r
  have hr : Pick.Rel (Sub.openAt (Pick.tpl r)) newest r := rfl
  unfold X block at hf
  have h1 := Mini.inst r hf
  rw [Ty.sub, row_sub false (old hb) hc.wk hr.wk
    (show Pick.Rel (Sub.lift (Sub.openAt (Pick.tpl r)) 2) newest newest from rfl)] at h1
  have h2 := Mini.inst s h1
  have hb' : Sub.openAt (Pick.tpl s) (.old b) = Tpl.atom b := rfl
  rw [row_sub false hb' (up_rel c s) (up_rel r s)
    (show Pick.Rel (Sub.openAt (Pick.tpl s)) newest s from rfl)] at h2
  exact h2

/-- The first numeral type, abstracting over a binary variable c. -/
def scheme (b : W 0) : Ty W :=
  .all 2 (.arr (X (.old b) newest) (Y (.old b) newest))

theorem D_typed (b : W 0) : Mini [] Tm.D (scheme b) := by
  refine Mini.gen (Mini.lam (binary_block ..) (Mini.gen (Mini.gen ?_)))
  let a : Fresh (Fresh (Fresh W)) 0 := .old (.old (.old b))
  let c : Pick (Fresh (Fresh (Fresh W))) := up (up newest)
  let r : Pick (Fresh (Fresh (Fresh W))) := up newest
  let Z := U a c left r
  have hz : Binary Z := (binary_row false a c left r).1
  refine Mini.lam hz ?_
  have hf : Mini [Z,X a c] (.var 1) (X a c) := .var rfl
  have hx : Mini [Z,X a c] (.var 0) Z := .var rfl
  have inner := Mini.ap (useX hf left r) hx
  rw [middle] at inner
  have result := Mini.ap (useX hf right r) inner
  simp only [Ctx.wk, List.map_cons, List.map_nil, X, block_ren]
  exact result

private theorem at_branch {Γ : Ctx W} {f : Tm} {b : W 0} (h : Mini Γ f (scheme b))
    (c : Pick W) : Mini Γ f (.arr (X b c) (Y b c)) := by
  have a := Mini.inst c h
  have hb : Sub.openAt (Pick.tpl c) (.old b) = Tpl.atom b := rfl
  have hc : Pick.Rel (Sub.openAt (Pick.tpl c)) newest c := rfl
  rw [Ty.sub, block_sub false hb hc, block_sub true hb hc] at a
  exact a

theorem DD_typed (b : W 0) : Mini [] (.ap Tm.D Tm.D) (.arr (X b left) (Y b right)) := by
  refine Mini.ap ?_ (D_typed b)
  have hs : Binary (scheme b) := ⟨rfl,binary_block ..,binary_block ..⟩
  refine Mini.lam hs (Mini.lam (binary_block ..) ?_)
  have hf : Mini [X b left,scheme b] (.var 1) (scheme b) := .var rfl
  have hx : Mini [X b left,scheme b] (.var 0) (X b left) := .var rfl
  have h := Mini.ap (at_branch hf left) hx
  rw [overlap] at h
  exact Mini.ap (at_branch hf right) h

theorem K_typed (b : W 0) : Mini [] Tm.K (X b left) := by
  refine Mini.gen (Mini.gen ?_)
  let a : Fresh (Fresh W) 0 := .old (.old b)
  have hu := (binary_row false a left (up newest) newest).1
  exact .lam hu (.lam (binary_base a) (.var rfl))

theorem DDK : Mini [] (.ap (.ap Tm.D Tm.D) Tm.K) (Y OnlyBase.b (.inl true)) :=
  .ap (DD_typed _) (K_typed _)

end FomegaCollapse.TwoExample
