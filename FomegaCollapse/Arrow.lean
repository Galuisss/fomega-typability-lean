import FomegaCollapse.Observe
import FomegaCollapse.Pi
import FomegaCollapse.Product

namespace FomegaCollapse
open Code
noncomputable section

namespace Fam
variable {X Y : Type} [Inhabited Y] {A : Fam X} {B : Fam Y} {a b : Code}

def hom (A : Fam X) (B : Fam Y) : Fam (Dim → X → Y) :=
  A.pi (fun u _ => B.pull u)

def constCode : Code := cl% (fun b u _x => Fam.pullCode •ₐ b •ₐ u)
def homCode : Code := cl% (fun a b => piCode •ₐ a •ₐ (constCode •ₐ b))

theorem Valid.hom (ha : A.Valid a) (hb : B.Valid b) :
    (A.hom B).Valid (homCode •ₐ a •ₐ b) := by
  have h : Dep A (fun u _ => B.pull u) (constCode •ₐ b) := by
    constructor
    · intro u x p _
      simpa [constCode] using hb.pull u
    · intro u v x _
      exact (pull_comp B u v).symm
  unfold Fam.hom
  simpa [homCode] using ha.pi h

theorem Modest.hom (A : Fam X) (hb : B.Modest) : (A.hom B).Modest :=
  Modest.pi (fun ⦃u _⦄ _ => hb.pull u)

theorem pull_hom (A : Fam X) (B : Fam Y) (u : Dim) :
    (A.hom B).pull u = (A.pull u).hom (B.pull u) := by
  simp only [hom, pull_pi, pull_comp]

theorem hom_act (A : Fam X) (B : Fam Y) (u v : Dim) (f : Dim → X → Y) (w : Dim) :
    (A.hom B).act u v f w = f (v ≫ᵈ w) := rfl

theorem hom_eval {u : Dim} {f : Dim → X → Y} {p : Code} {x : X} {q : Code}
    (hf : (A.hom B).real u f p) (hx : A.real u x q) :
    B.real u (f Dim.id x) (p •ₐ ofDim Dim.id •ₐ q) := by
  change PiReal A (fun v _ => B.pull v) u f p at hf
  have h := hf.app Dim.id (x := x) (q := q) (by simpa using hx)
  simpa using h

theorem hom_eval_ok {u : Dim} {f : Dim → X → Y} {x : X}
    (hf : (A.hom B).ok u f) (hx : A.ok u x) : B.ok u (f Dim.id x) := by
  obtain ⟨_,hp⟩ := hf
  obtain ⟨_,hq⟩ := hx
  exact ⟨_,hom_eval hp hq⟩

theorem hom_nat {u : Dim} {f : Dim → X → Y} {x : X} (v : Dim)
    (hf : (A.hom B).ok u f) (hx : A.ok u x) :
    B.act u v (f Dim.id x) = f v (A.act u v x) := by
  obtain ⟨p,hp⟩ := hf
  change PiReal A (fun v _ => B.pull v) u f p at hp
  simpa using hp.nat Dim.id v (x := x) (by simpa)

end Fam

namespace Form
open Fam

abbrev ArrowPoint := (Dim → Point → Point) × (Dim → Point × Point → Point)

def arrP (A B : Form) : Fam ArrowPoint :=
  (A.pos.hom B.pos).prod ((A.pos.prod B.neg).hom A.neg)

def arrN (A B : Form) : Fam (Point × Point) := A.pos.prod B.neg

def arrRead (A B : Form) (u : Dim) (f : ArrowPoint) (z : Point × Point) : Tree :=
  .arr (A.observe u z.1 (f.2 Dim.id z)) (B.observe u (f.1 Dim.id z.1) z.2)

def arr (A B : Form) : Form where
  pos := (arrP A B).pack
  core := (arrN A B).pack
  read u p q := arrRead A B u ((arrP A B).unpack u p) ((arrN A B).unpack u q)

def arrNCode : Code :=
  cl% (fun a b => prodCode •ₐ (fst •ₐ a) •ₐ (negCode •ₐ (fst •ₐ (snd •ₐ b))))

def arrPCode : Code :=
  cl% (fun a b => prodCode •ₐ (homCode •ₐ (fst •ₐ a) •ₐ (fst •ₐ b))
    •ₐ (homCode •ₐ (arrNCode •ₐ a •ₐ b) •ₐ (negCode •ₐ (fst •ₐ (snd •ₐ a)))))

def arrReadCode : Code :=
  cl% (fun a b u p q => treeArr
    •ₐ (observeCode •ₐ a •ₐ u •ₐ (fst •ₐ q) •ₐ (snd •ₐ p •ₐ ofDim Dim.id •ₐ q))
    •ₐ (observeCode •ₐ b •ₐ u •ₐ (fst •ₐ p •ₐ ofDim Dim.id •ₐ (fst •ₐ q)) •ₐ (snd •ₐ q)))

def arrCode : Code :=
  cl% (fun a b => pair (arrPCode •ₐ a •ₐ b)
    (pair (arrNCode •ₐ a •ₐ b) (arrReadCode •ₐ a •ₐ b)))

@[simp] theorem pull_arrP (A B : Form) (u : Dim) :
    arrP (A.pull u) (B.pull u) = (arrP A B).pull u := by
  simp only [arrP, pull_pos, pull_neg, prod_pull, ← pull_hom]

@[simp] theorem pull_arrN (A B : Form) (u : Dim) :
    arrN (A.pull u) (B.pull u) = (arrN A B).pull u := by
  simp only [arrN, pull_pos, pull_neg, prod_pull]

theorem pull_arr (A B : Form) (u : Dim) : (A.arr B).pull u = (A.pull u).arr (B.pull u) := by
  conv => lhs; unfold Form.pull
  simp only [Form.arr, arrRead, pull_arrP, pull_arrN, pack_pull, unpack_pull, pull_observe]

theorem arrP_act (A B : Form) (u v : Dim) (f : ArrowPoint) :
    (arrP A B).act u v f =
      (fun w => f.1 (v ≫ᵈ w), fun w => f.2 (v ≫ᵈ w)) := rfl

theorem arrN_act (A B : Form) (u v : Dim) (x t : Point) :
    (arrN A B).act u v (x,t) = (A.pos.act u v x, B.neg.act u v t) := rfl

variable {A B : Form} {a b : Code} {u : Dim} {f : ArrowPoint} {n : Point × Point}
  {x t : Point}

theorem Real.arrP (ha : A.Real a) (hb : B.Real b) :
    (Form.arrP A B).Valid (arrPCode •ₐ a •ₐ b) := by
  unfold Form.arrP
  simpa [arrPCode, arrNCode, pc, nc] using
    (ha.pos.hom hb.pos).prod ((ha.pos.prod hb.neg).hom ha.neg)

theorem Real.arrN (ha : A.Real a) (hb : B.Real b) :
    (Form.arrN A B).Valid (arrNCode •ₐ a •ₐ b) := by
  unfold Form.arrN
  simpa [arrNCode, pc, nc] using ha.pos.prod hb.neg

theorem Real.arrPM (ha : A.Real a) (hb : B.Real b) :
    (Form.arrP A B).Modest :=
  (Modest.hom _ hb.pm).prod (Modest.hom _ ha.nm.neg)

theorem Real.arrNM (ha : A.Real a) (hb : B.Real b) :
    (Form.arrN A B).Modest := ha.pm.prod hb.nm.neg

theorem Real.arr_read (ha : A.Real a) (hb : B.Real b)
    (hf : (Form.arrP A B).ok u f) (hn : (Form.arrN A B).ok u (x,t)) :
    (A.arr B).read u ((Form.arrP A B).embed u f) ((Form.arrN A B).embed u (x,t)) =
      .arr (A.observe u x (f.2 Dim.id (x,t))) (B.observe u (f.1 Dim.id x) t) := by
  simp only [Form.arr, (ha.arrPM hb).unpack_embed hf, (ha.arrNM hb).unpack_embed hn, arrRead]

theorem Real.arrP_act (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hf : (Form.arrP A B).ok u f) :
    (A.arr B).pos.act u v ((Form.arrP A B).embed u f) =
      (Form.arrP A B).embed (u ≫ᵈ v)
        (fun w => f.1 (v ≫ᵈ w), fun w => f.2 (v ≫ᵈ w)) :=
  (ha.arrP hb).act_embed v hf

theorem Real.arrN_act (ha : A.Real a) (hb : B.Real b) (v : Dim)
    (hn : (Form.arrN A B).ok u (x,t)) :
    (A.arr B).core.act u v ((Form.arrN A B).embed u (x,t)) =
      (Form.arrN A B).embed (u ≫ᵈ v) (A.pos.act u v x, B.neg.act u v t) :=
  (ha.arrN hb).act_embed v hn


theorem Real.arr_read_nat (ha : A.Real a) (hb : B.Real b)
    (v : Dim) (hf : (Form.arrP A B).ok u f) (hn : (Form.arrN A B).ok u (x,t)) :
    (arrRead A B u f (x,t)).act v =
      arrRead A B (u ≫ᵈ v) ((Form.arrP A B).act u v f) ((Form.arrN A B).act u v (x,t)) := by
  have hn' := hn
  rw [Form.arrN, prod_ok] at hn'
  rw [Form.arrP, prod_ok] at hf
  have hp := hom_eval_ok hf.1 hn'.1
  have hm := hom_eval_ok hf.2 hn
  simp only [arrRead, Tree.act_arr, ha.observe_nat v hn'.1 hm, hb.observe_nat v hp hn'.2,
    hom_nat v hf.1 hn'.1, hom_nat v hf.2 hn, Form.arrP_act, Form.arrN_act, Dim.comp_id]
  rfl

theorem Real.arr_read_code (ha : A.Real a) (hb : B.Real b) {p q : Code}
    (hf : (Form.arrP A B).real u f p) (hn : (Form.arrN A B).real u (x,t) q) :
    arrReadCode •ₐ a •ₐ b •ₐ ofDim u •ₐ p •ₐ q =
      ofTree (arrRead A B u f (x,t)) := by
  have hp := hom_eval hf.1 hn.1
  have hm := hom_eval hf.2 hn
  have h₁ := ha.observe_real hn.1 hm
  have h₂ := hb.observe_real hp hn.2
  simp [arrReadCode, arrRead, h₁, h₂]

theorem Real.arr (ha : A.Real a) (hb : B.Real b) :
    (A.arr B).Real (arrCode •ₐ a •ₐ b) where
  pos := by
    simp only [Form.arr, pc, arrCode, B_app, C_app, S_app, I_app, mk_app, fst_pair]
    exact (ha.arrP hb).pack
  core := by
    simp only [Form.arr, nc, arrCode, B_app, C_app, S_app, I_app, mk_app, fst_pair, snd_pair]
    exact (ha.arrN hb).pack
  pm := pack_modest _
  nm := pack_modest _
  nat := by
    rintro u v _ _ ⟨_,f,hf,rfl⟩ ⟨_,⟨x,t⟩,hn,rfl⟩
    have fp : (Form.arrP A B).ok u f := ⟨_,hf⟩
    have np : (Form.arrN A B).ok u (x,t) := ⟨_,hn⟩
    have fp' := (ha.arrP hb).tr.act_ok v fp
    have np' := (ha.arrN hb).tr.act_ok v np
    rw [ha.arr_read hb fp np, ha.arrP_act hb v fp, ha.arrN_act hb v np]
    exact (ha.arr_read_nat hb v fp np).trans (ha.arr_read hb fp' np').symm
  read := by
    rintro u _ _ p q ⟨f,hf,rfl⟩ ⟨⟨x,t⟩,hn,rfl⟩
    rw [ha.arr_read hb ⟨_,hf⟩ ⟨_,hn⟩]
    simpa only [rc, arrCode, B_app, C_app, S_app, I_app, mk_app, snd_pair, arrRead] using
      ha.arr_read_code hb hf hn

end Form
end
end FomegaCollapse
