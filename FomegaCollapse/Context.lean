import FomegaCollapse.Observe

/-! Lists of formulas, positive inputs, and negative challenges. Codes for
lists are nested pairs. The terminal code is arbitrary. -/

namespace FomegaCollapse
abbrev Gam := List Form

namespace Gam
open Code

@[simp] def real : Gam → Code → Prop
  | [], _ => True
  | A::Γ, g => A.Real (fst •ₐ g) ∧ real Γ (snd •ₐ g)

def ok (Γ : Gam) : Prop := ∃ g, real Γ g

@[simp] def pReal : Gam → List Point → Code → Prop
  | [], p, _ => p = []
  | A::Γ, x::p, a => A.pos.real Dim.id x (fst •ₐ a) ∧ pReal Γ p (snd •ₐ a)
  | _::_, [], _ => False

@[simp] def nReal : Gam → List Point → Code → Prop
  | [], n, _ => n = []
  | A::Γ, y::n, a => A.neg.real Dim.id y (fst •ₐ a) ∧ nReal Γ n (snd •ₐ a)
  | _::_, [], _ => False

def pOk (Γ : Gam) (p : List Point) : Prop := ∃ a, pReal Γ p a
def nOk (Γ : Gam) (n : List Point) : Prop := ∃ a, nReal Γ n a

def pull (Γ : Gam) (u : Dim) : Gam := Γ.map (·.pull u)

@[simp] def pBase : Gam → List Point
  | [] => []
  | A::Γ => A.pos.pt Dim.id :: pBase Γ

@[simp] def nBase : Gam → List Point
  | [] => []
  | A::Γ => A.neg.pt Dim.id :: nBase Γ

@[simp] def pAct : Gam → Dim → List Point → List Point
  | A::Γ, u, x::p => A.pos.act Dim.id u x :: pAct Γ u p
  | _, _, _ => []

@[simp] def nAct : Gam → Dim → List Point → List Point
  | A::Γ, u, y::n => A.neg.act Dim.id u y :: nAct Γ u n
  | _, _, _ => []

@[simp] def join : Gam → List Point → List Point → List Point
  | A::Γ, y::n, z::m => A.core.joinN Dim.id y z :: join Γ n m
  | _, _, _ => []

@[simp] def hide : Gam → List Point → List Point
  | A::Γ, x::n => A.core.hideN Dim.id x :: hide Γ n
  | _, _ => []

@[simp] def view : Gam → List Point → List Point → List Tree
  | A::Γ, x::p, y::n => A.observe Dim.id x y :: view Γ p n
  | _, _, _ => []

def pGet (p : List Point) (i : Nat) : Point := p[i]?.getD default

@[simp] def nPut : Gam → Nat → Point → List Point
  | [], _, _ => []
  | _::Γ, 0, t => t :: nBase Γ
  | A::Γ, i+1, t => A.neg.pt Dim.id :: nPut Γ i t

def pullCode : Nat → Code
  | 0 => cl% (fun _g _u => I)
  | k+1 => cl% (fun g u =>
      pair (Form.pullCode •ₐ (fst •ₐ g) •ₐ u) (pullCode k •ₐ (snd •ₐ g) •ₐ u))

def pBaseCode : Nat → Code
  | 0 => cl% (fun _g => I)
  | k+1 => cl% (fun g => pair (fst •ₐ (fst •ₐ (fst •ₐ g)) •ₐ ofDim Dim.id)
      (pBaseCode k •ₐ (snd •ₐ g)))

private def negOf := cl% (fun a => Fam.negCode •ₐ (fst •ₐ (snd •ₐ a)))

def nBaseCode : Nat → Code
  | 0 => cl% (fun _g => I)
  | k+1 => cl% (fun g => pair (fst •ₐ (negOf •ₐ (fst •ₐ g)) •ₐ ofDim Dim.id)
      (nBaseCode k •ₐ (snd •ₐ g)))

def pActCode : Nat → Code
  | 0 => cl% (fun _g _u _p => I)
  | k+1 => cl% (fun g u p =>
      pair (fst •ₐ (snd •ₐ (fst •ₐ (fst •ₐ g))) •ₐ ofDim Dim.id •ₐ u •ₐ (fst •ₐ p))
        (pActCode k •ₐ (snd •ₐ g) •ₐ u •ₐ (snd •ₐ p)))

def nActCode : Nat → Code
  | 0 => cl% (fun _g _u _n => I)
  | k+1 => cl% (fun g u n =>
      pair (fst •ₐ (snd •ₐ (negOf •ₐ (fst •ₐ g))) •ₐ ofDim Dim.id •ₐ u •ₐ (fst •ₐ n))
        (nActCode k •ₐ (snd •ₐ g) •ₐ u •ₐ (snd •ₐ n)))

def joinCode : Nat → Code
  | 0 => cl% (fun _g _n _m => I)
  | k+1 => cl% (fun g n m =>
      pair (Fam.joinNCode •ₐ (fst •ₐ (snd •ₐ (fst •ₐ g))) •ₐ ofDim Dim.id •ₐ (fst •ₐ n) •ₐ (fst •ₐ m))
        (joinCode k •ₐ (snd •ₐ g) •ₐ (snd •ₐ n) •ₐ (snd •ₐ m)))

def hideCode : Nat → Code
  | 0 => cl% (fun _g _n => I)
  | k+1 => cl% (fun g n =>
      pair (Fam.hideNCode •ₐ (fst •ₐ (snd •ₐ (fst •ₐ g))) •ₐ ofDim Dim.id •ₐ (fst •ₐ n))
        (hideCode k •ₐ (snd •ₐ g) •ₐ (snd •ₐ n)))

def pGetCode : Nat → Code
  | 0 => fst
  | i+1 => cl% (fun p => pGetCode i •ₐ (snd •ₐ p))

def nPutCode : Nat → Nat → Code
  | 0, _ => cl% (fun _g _t => I)
  | k+1, 0 => cl% (fun g t => pair t (nBaseCode k •ₐ (snd •ₐ g)))
  | k+1, i+1 => cl% (fun g t =>
      pair (fst •ₐ (negOf •ₐ (fst •ₐ g)) •ₐ ofDim Dim.id)
        (nPutCode k i •ₐ (snd •ₐ g) •ₐ t))

variable {Γ : Gam} {A : Form} {g a b c : Code} {u : Dim} {p n m : List Point} {x y : Point}

@[simp] theorem pull_nil (u : Dim) : pull [] u = [] := rfl
@[simp] theorem pull_cons (A : Form) (Γ : Gam) (u : Dim) :
    pull (A::Γ) u = A.pull u :: pull Γ u := rfl
@[simp] theorem pull_length (Γ : Gam) (u : Dim) : (pull Γ u).length = Γ.length := by
  simp [pull]
@[simp] theorem pull_id (Γ : Gam) : pull Γ Dim.id = Γ := by simp [pull]
theorem pull_comp (Γ : Gam) (u v : Dim) :
    pull (pull Γ u) v = pull Γ (u ≫ᵈ v) := by simp [pull, Function.comp_def, Form.pull_comp]

theorem real.cons (ha : A.Real a) (h : real Γ g) : real (A::Γ) (pair a g) := by
  simpa using And.intro ha h

theorem pReal.cons (hx : A.pos.real Dim.id x a) (hp : pReal Γ p b) :
    pReal (A::Γ) (x::p) (pair a b) := by simpa using And.intro hx hp

theorem nReal.cons (hy : A.neg.real Dim.id y a) (hn : nReal Γ n b) :
    nReal (A::Γ) (y::n) (pair a b) := by simpa using And.intro hy hn

@[simp] theorem ok_nil : ok [] := ⟨I, trivial⟩
@[simp] theorem ok_cons : ok (A::Γ) ↔ A.Ok ∧ ok Γ := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨g,hg⟩⟩
    exact ⟨_, real.cons ha hg⟩

@[simp] theorem pOk_nil : pOk [] p ↔ p = [] := ⟨fun ⟨_,h⟩ => h, fun h => ⟨I,h⟩⟩
@[simp] theorem nOk_nil : nOk [] n ↔ n = [] := ⟨fun ⟨_,h⟩ => h, fun h => ⟨I,h⟩⟩
@[simp] theorem pOk_cons_nil : ¬ pOk (A::Γ) [] := by simp [pOk]
@[simp] theorem nOk_cons_nil : ¬ nOk (A::Γ) [] := by simp [nOk]

@[simp] theorem pOk_cons : pOk (A::Γ) (x::p) ↔ A.pos.ok Dim.id x ∧ pOk Γ p := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨a,hx⟩,⟨b,hp⟩⟩
    exact ⟨_,pReal.cons hx hp⟩

@[simp] theorem nOk_cons : nOk (A::Γ) (y::n) ↔ A.neg.ok Dim.id y ∧ nOk Γ n := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨a,hy⟩,⟨b,hn⟩⟩
    exact ⟨_,nReal.cons hy hn⟩

theorem real.ok (h : real Γ g) : ok Γ := ⟨_,h⟩
theorem pReal.ok (h : pReal Γ p a) : pOk Γ p := ⟨_,h⟩
theorem nReal.ok (h : nReal Γ n a) : nOk Γ n := ⟨_,h⟩

theorem ok.nModest (h : ok Γ) (hn : nReal Γ n a) (hm : nReal Γ m a) : n = m := by
  induction Γ generalizing n m a with
  | nil => simpa using (show n = [] from hn).trans (show m = [] from hm).symm
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases n <;> cases m <;> simp only [nReal] at hn hm
    all_goals try contradiction
    exact List.cons.injEq .. |>.mpr ⟨ha.nm.neg hn.1 hm.1, ih hg hn.2 hm.2⟩

theorem real.pull (h : real Γ g) (u : Dim) :
    real (Gam.pull Γ u) (pullCode Γ.length •ₐ g •ₐ ofDim u) := by
  induction Γ generalizing g with
  | nil => trivial
  | cons A Γ ih =>
    simpa [pullCode] using And.intro (h.1.pull u) (ih h.2)

theorem real.pBase (h : real Γ g) : pReal Γ (Gam.pBase Γ) (pBaseCode Γ.length •ₐ g) := by
  induction Γ generalizing g with
  | nil => rfl
  | cons A Γ ih =>
    simpa [pBaseCode, Fam.baseCode, Form.pc] using And.intro (h.1.pos.tr.pt Dim.id) (ih h.2)

theorem real.nBase (h : real Γ g) : nReal Γ (Gam.nBase Γ) (nBaseCode Γ.length •ₐ g) := by
  induction Γ generalizing g with
  | nil => rfl
  | cons A Γ ih =>
    simpa [nBaseCode, negOf, Fam.baseCode, Form.nc] using And.intro (h.1.neg.tr.pt Dim.id) (ih h.2)

theorem real.pAct (h : real Γ g) (u : Dim) (hp : pReal Γ p a) :
    pReal (Gam.pull Γ u) (Gam.pAct Γ u p) (pActCode Γ.length •ₐ g •ₐ ofDim u •ₐ a) := by
  induction Γ generalizing g p a with
  | nil => cases p <;> simp_all
  | cons A Γ ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      simpa [pActCode, Fam.actCode, Form.pc] using
        And.intro (h.1.pos.tr.act u hp.1) (ih h.2 hp.2)

theorem real.nAct (h : real Γ g) (u : Dim) (hn : nReal Γ n a) :
    nReal (Gam.pull Γ u) (Gam.nAct Γ u n) (nActCode Γ.length •ₐ g •ₐ ofDim u •ₐ a) := by
  induction Γ generalizing g n a with
  | nil => cases n <;> simp_all
  | cons A Γ ih =>
    cases n with
    | nil => contradiction
    | cons y n =>
      simpa [nActCode, negOf, Fam.actCode, Form.nc] using
        And.intro (h.1.neg.tr.act u hn.1) (ih h.2 hn.2)

theorem real.join (h : real Γ g) (hn : nReal Γ n a) (hm : nReal Γ m b) :
    nReal Γ (Gam.join Γ n m) (joinCode Γ.length •ₐ g •ₐ a •ₐ b) := by
  induction Γ generalizing g n m a b with
  | nil => cases n <;> cases m <;> simp_all
  | cons A Γ ih =>
    cases n <;> cases m <;> simp only [nReal] at hn hm
    all_goals try contradiction
    simpa [joinCode, Form.nc, Form.neg] using
      And.intro (h.1.core.joinN_real hn.1 hm.1) (ih h.2 hn.2 hm.2)

theorem real.hide (h : real Γ g) (hn : nReal (Gam.pull Γ Dim.wk) n a) :
    nReal Γ (Gam.hide Γ n) (hideCode Γ.length •ₐ g •ₐ a) := by
  induction Γ generalizing g n a with
  | nil => cases n <;> simp_all
  | cons A Γ ih =>
    cases n with
    | nil => contradiction
    | cons y n =>
      simp only [pull_cons, nReal, Form.pull_neg, Fam.pull_real, Dim.comp_id] at hn
      have h' : A.neg.real (Dim.id ≫ᵈ Dim.wk) y (fst •ₐ a) := by simpa using hn.1
      simpa [hideCode, Form.nc, Form.neg] using And.intro (h.1.core.hideN_real h') (ih h.2 hn.2)

variable {i : Nat}

theorem pReal.pGet (hp : pReal Γ p a) (e : Γ[i]? = some A) :
    A.pos.real Dim.id (Gam.pGet p i) (pGetCode i •ₐ a) := by
  induction Γ generalizing i p a with
  | nil => simp at e
  | cons B Γ ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      cases i with
      | zero =>
        simp at e
        subst A
        exact hp.1
      | succ i =>
        simp [Gam.pGet, pGetCode]
        exact ih hp.2 (by simpa using e)

theorem real.nPut (h : real Γ g) (e : Γ[i]? = some A) (hy : A.neg.real Dim.id y a) :
    nReal Γ (Gam.nPut Γ i y) (nPutCode Γ.length i •ₐ g •ₐ a) := by
  induction Γ generalizing i g with
  | nil => simp at e
  | cons B Γ ih =>
    cases i with
    | zero =>
      simp at e
      subst A
      simpa [nPutCode] using And.intro hy (real.nBase h.2)
    | succ i =>
      simpa [nPutCode,negOf,Fam.baseCode,Form.nc] using
        And.intro (h.1.neg.tr.pt Dim.id) (ih h.2 (by simpa using e))

theorem ok.pull (h : ok Γ) (u : Dim) : ok (Gam.pull Γ u) := by
  obtain ⟨_,h⟩ := h
  exact (h.pull u).ok

theorem ok.pBase (h : ok Γ) : pOk Γ (Gam.pBase Γ) := by
  obtain ⟨_,h⟩ := h
  exact h.pBase.ok

theorem ok.nBase (h : ok Γ) : nOk Γ (Gam.nBase Γ) := by
  obtain ⟨_,h⟩ := h
  exact h.nBase.ok

theorem ok.pAct (h : ok Γ) (u : Dim) (hp : pOk Γ p) :
    pOk (Gam.pull Γ u) (Gam.pAct Γ u p) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hp⟩ := hp
  exact (h.pAct u hp).ok

theorem ok.nAct (h : ok Γ) (u : Dim) (hn : nOk Γ n) :
    nOk (Gam.pull Γ u) (Gam.nAct Γ u n) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hn⟩ := hn
  exact (h.nAct u hn).ok

theorem ok.join (h : ok Γ) (hn : nOk Γ n) (hm : nOk Γ m) :
    nOk Γ (Gam.join Γ n m) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hn⟩ := hn
  obtain ⟨_,hm⟩ := hm
  exact (h.join hn hm).ok

theorem ok.hide (h : ok Γ) (hn : nOk (Gam.pull Γ Dim.wk) n) :
    nOk Γ (Gam.hide Γ n) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hn⟩ := hn
  exact (h.hide hn).ok

theorem pOk.pGet (hp : pOk Γ p) (e : Γ[i]? = some A) :
    A.pos.ok Dim.id (Gam.pGet p i) := by
  obtain ⟨_,hp⟩ := hp
  exact ⟨_,hp.pGet e⟩

theorem ok.nPut (h : ok Γ) (e : Γ[i]? = some A) (hy : A.neg.ok Dim.id y) :
    nOk Γ (Gam.nPut Γ i y) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hy⟩ := hy
  exact (h.nPut e hy).ok

theorem ok.get (h : ok Γ) (e : Γ[i]? = some A) : A.Ok := by
  induction Γ generalizing i with
  | nil => simp at e
  | cons B Γ ih =>
    cases i with
    | zero => cases e; exact (ok_cons.mp h).1
    | succ i => exact ih (ok_cons.mp h).2 (by simpa using e)

theorem view_length (hp : pOk Γ p) (hn : nOk Γ n) : (view Γ p n).length = Γ.length := by
  induction Γ generalizing p n with
  | nil => cases p <;> cases n <;> rfl
  | cons A Γ ih =>
    cases p <;> cases n <;> simp_all

theorem view_nPut (hp : pOk Γ p) (e : Γ[i]? = some A) (y : Point) :
    (view Γ p (nPut Γ i y))[i]? = some (A.observe Dim.id (pGet p i) y) := by
  induction Γ generalizing i p with
  | nil => simp at e
  | cons B Γ ih =>
    cases p with
    | nil => simp at hp
    | cons x p =>
      cases i with
      | zero => cases e; rfl
      | succ i =>
        simpa [pGet] using ih (pOk_cons.mp hp).2 (i := i) (by simpa using e)

theorem pAct_id (h : ok Γ) (hp : pOk Γ p) : pAct Γ Dim.id p = p := by
  induction Γ generalizing p with
  | nil => cases p <;> simp_all
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases p with
    | nil => simp at hp
    | cons x p =>
      obtain ⟨hx,hs⟩ := pOk_cons.mp hp
      rw [pAct, ha.pos.laws.id hx, ih hg hs]

theorem nAct_id (h : ok Γ) (hn : nOk Γ n) : nAct Γ Dim.id n = n := by
  induction Γ generalizing n with
  | nil => cases n <;> simp_all
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases n with
    | nil => simp at hn
    | cons y n =>
      obtain ⟨hy,hs⟩ := nOk_cons.mp hn
      rw [nAct, ha.neg.laws.id hy, ih hg hs]

theorem pAct_comp (h : ok Γ) (u v : Dim) (hp : pOk Γ p) :
    pAct (pull Γ u) v (pAct Γ u p) = pAct Γ (u ≫ᵈ v) p := by
  induction Γ generalizing p with
  | nil => cases p <;> rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases p with
    | nil => simp at hp
    | cons x p =>
      obtain ⟨hx,hs⟩ := pOk_cons.mp hp
      simp only [pAct, pull_cons, ih hg hs, Form.pull_pos, Fam.pull_act, Dim.comp_id]
      simp only [List.cons.injEq, and_true]
      simpa only [Dim.id_comp] using ha.pos.laws.comp u v hx

theorem nAct_comp (h : ok Γ) (u v : Dim) (hn : nOk Γ n) :
    nAct (pull Γ u) v (nAct Γ u n) = nAct Γ (u ≫ᵈ v) n := by
  induction Γ generalizing n with
  | nil => cases n <;> rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases n with
    | nil => simp at hn
    | cons y n =>
      obtain ⟨hy,hs⟩ := nOk_cons.mp hn
      simp only [nAct, pull_cons, ih hg hs, Form.pull_neg, Fam.pull_act, Dim.comp_id,
        List.cons.injEq, and_true]
      simpa only [Dim.id_comp] using ha.neg.laws.comp u v hy

theorem pBase_act (h : ok Γ) (u : Dim) : pAct Γ u (pBase Γ) = pBase (pull Γ u) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    simp [ha.pos.laws.pt, ih hg]

theorem nBase_act (h : ok Γ) (u : Dim) : nAct Γ u (nBase Γ) = nBase (pull Γ u) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    simp [ha.neg.laws.pt, ih hg]

theorem pGet_act (hp : pOk Γ p) (e : Γ[i]? = some A) (u : Dim) :
    pGet (pAct Γ u p) i = A.pos.act Dim.id u (pGet p i) := by
  induction Γ generalizing p i with
  | nil => simp at e
  | cons B Γ ih =>
    cases p with
    | nil => simp at hp
    | cons x p =>
      cases i with
      | zero => cases e; rfl
      | succ i => simpa [pGet] using ih (i := i) (pOk_cons.mp hp).2 (by simpa using e)

theorem nPut_act (h : ok Γ) (e : Γ[i]? = some A) (u : Dim) (y : Point) :
    nAct Γ u (nPut Γ i y) = nPut (pull Γ u) i (A.neg.act Dim.id u y) := by
  induction Γ generalizing i with
  | nil => simp at e
  | cons B Γ ih =>
    obtain ⟨⟨_,hb⟩,hg⟩ := ok_cons.mp h
    cases i with
    | zero => cases e; simp [nBase_act hg]
    | succ i => simp [hb.neg.laws.pt, ih (i := i) hg (by simpa using e)]

theorem join_act (h : ok Γ) (u : Dim) (hn : nOk Γ n) (hm : nOk Γ m) :
    nAct Γ u (join Γ n m) = join (pull Γ u) (nAct Γ u n) (nAct Γ u m) := by
  induction Γ generalizing n m with
  | nil => cases n <;> cases m <;> rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases n <;> cases m <;> simp only [nOk_cons_nil, nOk_cons] at hn hm
    all_goals try contradiction
    simp only [nAct, join, pull_cons, ih hg hn.2 hm.2, Form.pull_core, Fam.joinN_pull,
      Dim.comp_id, List.cons.injEq, and_true]
    simpa only [Form.neg, Dim.id_comp] using ha.core.joinN_act u hn.1 hm.1

theorem hide_act (h : ok Γ) (u : Dim) (hn : nOk (pull Γ Dim.wk) n) :
    nAct Γ u (hide Γ n) = hide (pull Γ u) (nAct (pull Γ Dim.wk) (Dim.lift u) n) := by
  induction Γ generalizing n with
  | nil => cases n <;> rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases n with
    | nil => simp at hn
    | cons y n =>
      simp only [pull_cons, nOk_cons, Form.pull_neg, Fam.pull_ok, Dim.comp_id] at hn
      have h' : A.neg.ok (Dim.id ≫ᵈ Dim.wk) y := by simpa using hn.1
      simp only [nAct, hide, pull_cons, ih hg hn.2, Form.pull_core, Fam.hideN_pull,
        Form.pull_neg, Fam.pull_act, Dim.comp_id, List.cons.injEq, and_true]
      simpa only [Form.neg, Dim.id_comp] using ha.core.hideN_act u h'

theorem view_act (h : ok Γ) (u : Dim) (hp : pOk Γ p) (hn : nOk Γ n) :
    view (pull Γ u) (pAct Γ u p) (nAct Γ u n) = (view Γ p n).map (·.act u) := by
  induction Γ generalizing p n with
  | nil => cases p <;> cases n <;> rfl
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases p <;> cases n <;> simp only [pOk_cons_nil,pOk_cons,nOk_cons_nil,nOk_cons] at hp hn
    all_goals try contradiction
    simp [ha.observe_nat u hp.1 hn.1, ih hg hp.2 hn.2]

private theorem join_lookup (h : ok Γ) (b : Bool) (hp : pOk Γ p) (hn : nOk Γ n)
    (hm : nOk Γ m) {j : Nat} {T : Tree}
    (e : (view Γ p (if b then m else n))[j]? = some T) :
    ∃ U, (view Γ p (join Γ n m))[j]? = some U ∧
      ∀ ⦃Δ t⦄, Good Δ t U → Good Δ t T := by
  induction Γ generalizing p n m j with
  | nil => cases p <;> simp at e
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases p <;> cases n <;> cases m <;> simp only
      [pOk_cons_nil,pOk_cons,nOk_cons_nil,nOk_cons] at hp hn hm
    all_goals try contradiction
    rename_i x p y n z m
    have eq : (if b then z::m else y::n) =
        (if b then z else y) :: (if b then m else n) := by cases b <;> rfl
    rw [eq, view] at e
    rw [join, view]
    cases j with
    | zero =>
      cases e
      exact ⟨_, rfl, fun _ _ => ha.good_join b hp.1 hn.1 hm.1⟩
    | succ j => exact ih hg hp.2 hn.2 hm.2 (j := j) (by simpa using e)

private theorem hide_lookup (h : ok Γ) (hp : pOk Γ p) (hn : nOk (pull Γ Dim.wk) n)
    {j : Nat} {T : Tree}
    (e : (view (pull Γ Dim.wk) (pAct Γ Dim.wk p) n)[j]? = some T) :
    ∃ U, (view Γ p (hide Γ n))[j]? = some U ∧
      ∀ ⦃Δ t⦄, Good Δ t U → Good (Δ.map (·.act Dim.wk)) t T := by
  induction Γ generalizing p n j with
  | nil => cases p <;> simp at e
  | cons A Γ ih =>
    obtain ⟨⟨_,ha⟩,hg⟩ := ok_cons.mp h
    cases p <;> cases n <;> simp only [pull_cons,pOk_cons_nil,pOk_cons,
      nOk_cons_nil,nOk_cons,Form.pull_neg,Fam.pull_ok,Dim.comp_id] at hp hn
    all_goals try contradiction
    rename_i x p y n
    rw [pull_cons, pAct, view] at e
    rw [hide, view]
    cases j with
    | zero =>
      cases e
      refine ⟨_, rfl, ?_⟩
      intro Δ t g
      have hy : A.neg.ok (Dim.id ≫ᵈ Dim.wk) y := by simpa using hn.1
      simpa using ha.good_hide hp.1 hy g
    | succ j => exact ih hg hp.2 hn.2 (j := j) (by simpa using e)

variable {t : Tm} {T : Tree}

theorem good_join (h : ok Γ) (b : Bool) (hp : pOk Γ p) (hn : nOk Γ n) (hm : nOk Γ m)
    (g : Good (view Γ p (if b then m else n)) t T) :
    Good (view Γ p (join Γ n m)) t T := by
  apply g.mono
  intro j U e
  obtain ⟨_,k,hk⟩ := join_lookup h b hp hn hm e
  exact hk (Good.var k)

theorem good_hide (h : ok Γ) (hp : pOk Γ p) (hn : nOk (pull Γ Dim.wk) n)
    (g : Good (view (pull Γ Dim.wk) (pAct Γ Dim.wk p) n) t T) :
    Good ((view Γ p (hide Γ n)).map (·.act Dim.wk)) t T := by
  apply g.mono
  intro j U e
  obtain ⟨_,k,hk⟩ := hide_lookup h hp hn e
  exact hk (Good.var k)

theorem good_var (hp : pOk Γ p) (e : Γ[i]? = some A) (y : Point) :
    Good (view Γ p (nPut Γ i y)) (.var i) (A.observe Dim.id (pGet p i) y) :=
  Good.var (view_nPut hp e y)

end Gam
end FomegaCollapse
