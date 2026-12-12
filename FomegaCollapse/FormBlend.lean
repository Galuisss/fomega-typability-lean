import FomegaCollapse.Form
import FomegaCollapse.Blend

namespace FomegaCollapse.Form

open Code Dim

variable {A B : Form} {a b : Code} {c d : Nat} {u v : Dim} {i : Bool}

/-- The two component observations are selected by the image of coordinate c. -/
noncomputable def blend (c : Nat) (A B : Form) : Form where
  pos := Fam.blend c A.pos B.pos
  core := Fam.blend c A.core B.core
  read u x y :=
    let w := ins c ≫ᵈ u
    match u c with
    | .inl i => (if i then B else A).read w x y
    | .inr d =>
      let p := (A.pos.prod B.pos).unpack w x
      let q := (A.core.prod B.core).unpack w y
      .sel d (A.read w p.1 q.1) (B.read w p.2 q.2)

@[simp] theorem blend_pos (c : Nat) (A B : Form) :
    (blend c A B).pos = Fam.blend c A.pos B.pos := rfl

@[simp] theorem blend_core (c : Nat) (A B : Form) :
    (blend c A B).core = Fam.blend c A.core B.core := rfl

theorem blend_read_inl (A B : Form) (h : u c = .inl i) :
    (blend c A B).read u = (if i then B else A).read (ins c ≫ᵈ u) := by
  funext x y; simp [blend,h]

theorem blend_read_inr (A B : Form) (h : u c = .inr d) (x y : Point) :
    (blend c A B).read u x y =
      let w := ins c ≫ᵈ u
      let p := (A.pos.prod B.pos).unpack w x
      let q := (A.core.prod B.core).unpack w y
      Tree.sel d (A.read w p.1 q.1) (B.read w p.2 q.2) := by
  simp only [blend,h]

private theorem ext {A B : Form} (hp : A.pos = B.pos) (hn : A.core = B.core)
    (hr : ∀ u x y, A.read u x y = B.read u x y) : A = B := by
  have er := funext fun u => funext fun x => funext (hr u x)
  cases A; cases B; simp_all

theorem blend_pull_inl (A B : Form) {v : Dim} {c : Nat} {i : Bool} (h : v c = .inl i) :
    (blend c A B).pull v = (if i then B else A).pull (ins c ≫ᵈ v) := by
  apply ext
  · rw [pull_pos, blend_pos, Fam.blend_pull_inl _ _ h]
    cases i <;> rfl
  · rw [pull_core, blend_core, Fam.blend_pull_inl _ _ h]
    cases i <;> rfl
  · intro w x y
    rw [pull_read,pull_read,blend_read_inl _ _ (comp_inl h w),comp_assoc]

theorem blend_pull_inr (A B : Form) {v : Dim} {c d : Nat} (h : v c = .inr d) :
    (blend c A B).pull v = blend d (A.pull (cut v c d)) (B.pull (cut v c d)) := by
  apply ext
  · rw [pull_pos,blend_pos,Fam.blend_pull_inr _ _ h]; rfl
  · rw [pull_core,blend_core,Fam.blend_pull_inr _ _ h]; rfl
  · intro w x y
    cases e : w d with
    | inl i =>
      rw [pull_read,blend_read_inl _ _ ((comp_inr h w).trans e),blend_read_inl _ _ e]
      cases i <;> simp [← comp_assoc,cut_ins h]
    | inr k =>
      rw [pull_read,blend_read_inr _ _ ((comp_inr h w).trans e),blend_read_inr _ _ e]
      simp only [pull_read,pull_pos,pull_core,Fam.prod_pull,Fam.unpack_pull,← comp_assoc,cut_ins h]

private def bRead : Code := onNat fun c => onDim fun u =>
  let w := ofDim (ins c ≫ᵈ u)
  match u c with
  | .inl false => cl% (fun a _b => snd •ₐ (snd •ₐ a) •ₐ w)
  | .inl true  => cl% (fun _a b => snd •ₐ (snd •ₐ b) •ₐ w)
  | .inr d => cl% (fun a b x y => treeSel •ₐ ofNat d
      •ₐ (snd •ₐ (snd •ₐ a) •ₐ w •ₐ (fst •ₐ x) •ₐ (fst •ₐ y))
      •ₐ (snd •ₐ (snd •ₐ b) •ₐ w •ₐ (snd •ₐ x) •ₐ (snd •ₐ y)))

def blendCode : Code := cl% (fun c a b => pair
  (Fam.blendCode •ₐ c •ₐ (fst •ₐ a) •ₐ (fst •ₐ b)) (pair
    (Fam.blendCode •ₐ c •ₐ (fst •ₐ (snd •ₐ a)) •ₐ (fst •ₐ (snd •ₐ b)))
    (cl% (fun u => bRead •ₐ c •ₐ u •ₐ a •ₐ b))))

private theorem blend_nat (ha : A.Real a) (hb : B.Real b) (v : Dim)
    {x y : Point} (hx : (blend c A B).pos.ok u x) (hy : (blend c A B).core.ok u y) :
    ((blend c A B).read u x y).act v =
      (blend c A B).read (u ≫ᵈ v) ((blend c A B).pos.act u v x)
        ((blend c A B).core.act u v y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  rw [blend_pos] at hp ⊢
  rw [blend_core] at hq ⊢
  cases h : u c with
  | inl i =>
    rw [Fam.blend_real_inl _ _ h] at hp hq
    rw [blend_read_inl _ _ h,blend_read_inl _ _ (comp_inl h v),
        Fam.blend_act_inl _ _ h,Fam.blend_act_inl _ _ h,← comp_assoc]
    cases i
    · exact ha.nat v ⟨_,hp⟩ ⟨_,hq⟩
    · exact hb.nat v ⟨_,hp⟩ ⟨_,hq⟩
  | inr d =>
    rw [Fam.blend_real_inr _ _ h] at hp hq
    have ep := (ha.pm.prod hb.pm).unpack_real hp
    have eq := (ha.nm.prod hb.nm).unpack_real hq
    have na := ha.nat v ⟨_,ep.1⟩ ⟨_,eq.1⟩
    have nb := hb.nat v ⟨_,ep.2⟩ ⟨_,eq.2⟩
    rw [blend_read_inr _ _ h, Tree.act_sel]
    cases k : v d with
    | inl i =>
      rw [blend_read_inl _ _ ((comp_inr h v).trans k), Fam.blend_act_drop _ _ h k,
          Fam.blend_act_drop _ _ h k, ← comp_assoc]
      cases i
      · exact na
      · exact nb
    | inr l =>
      rw [blend_read_inr _ _ ((comp_inr h v).trans k), Fam.blend_act_inr _ _ h k,
          Fam.blend_act_inr _ _ h k, ← comp_assoc]
      simp only [Fam.pack, (ha.pm.prod hb.pm).unpack_embed
          ((ha.pos.prod hb.pos).tr.act_ok v ⟨_,ep⟩),
          (ha.nm.prod hb.nm).unpack_embed ((ha.core.prod hb.core).tr.act_ok v ⟨_,eq⟩),na,nb]
      rfl

theorem Real.blend (ha : A.Real a) (hb : B.Real b) (c : Nat) :
    (Form.blend c A B).Real (blendCode •ₐ ofNat c •ₐ a •ₐ b) where
  pos := by simpa [blendCode,pc] using ha.pos.blend hb.pos ha.pm hb.pm c
  core := by simpa [blendCode,nc] using ha.core.blend hb.core ha.nm hb.nm c
  pm := ha.pm.blend hb.pm c
  nm := ha.nm.blend hb.nm c
  nat := fun _ v _ _ hx hy => blend_nat ha hb v hx hy
  read := by
    intro u x y p q hx hy
    rw [blend_pos] at hx
    rw [blend_core] at hy
    cases h : u c with
    | inl i =>
      rw [Fam.blend_real_inl _ _ h] at hx hy
      rw [blend_read_inl _ _ h]
      cases i
      · simpa [blendCode,bRead,rc,h] using ha.read hx hy
      · simpa [blendCode,bRead,rc,h] using hb.read hx hy
    | inr d =>
      rw [Fam.blend_real_inr _ _ h] at hx hy
      rw [blend_read_inr _ _ h]
      have hp := (ha.pm.prod hb.pm).unpack_real hx
      have hq := (ha.nm.prod hb.nm).unpack_real hy
      have e := ha.read hp.1 hq.1
      have f := hb.read hp.2 hq.2
      simp only [rc] at e f
      simp [blendCode,bRead,rc,h,e,f]

end FomegaCollapse.Form
