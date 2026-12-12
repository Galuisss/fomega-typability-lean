import FomegaCollapse.Code
import Lean.Elab.Binders

/-! Bracket abstraction for graph codes and realizers for the operations
on dimensions and type trees. -/

namespace FomegaCollapse
namespace Code

def I : Code := S •ₐ K •ₐ K

@[simp] theorem I_app (x : Code) : I •ₐ x = x := by simp [I]

def B : Code := S •ₐ (K •ₐ S) •ₐ K

@[simp] theorem B_app (f g x : Code) :
    B •ₐ f •ₐ g •ₐ x = f •ₐ (g •ₐ x) := by simp [B]

def C : Code := S •ₐ (B •ₐ B •ₐ S) •ₐ (K •ₐ K)

@[simp] theorem C_app (f g x : Code) :
    C •ₐ f •ₐ g •ₐ x = f •ₐ x •ₐ g := by simp [C]

end Code

open Lean Meta Elab in
private partial def abstractCode (x : FVarId) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let call := mkApp2 (mkConst ``Code.app)
  if !e.containsFVar x then return call (mkConst ``Code.K) e
  if e.isFVarOf x then return mkConst ``Code.I
  if e.isAppOfArity ``Code.pair 2 then
    return ← abstractCode x (call (call (mkConst ``Code.mk) e.appFn!.appArg!) e.appArg!)
  if e.isAppOfArity ``Code.app 2 then
    let f := e.appFn!.appArg!
    let g := e.appArg!
    let op := if !f.containsFVar x then ``Code.B
      else if !g.containsFVar x then ``Code.C
      else ``Code.S
    let f ← if f.containsFVar x then abstractCode x f else pure f
    let g ← if g.containsFVar x then abstractCode x g else pure g
    return call (call (mkConst op) f) g
  throwError "cannot abstract {e}; use •ₐ or Code.pair to combine codes"

/-- Compile a lambda expression to graph combinators. Its bound variables
have type `Code`. Application uses `•ₐ`. -/
syntax:max "cl% " "(" "fun " ident+ " => " term ")" : term

open Lean Meta Elab Term in
elab_rules : term
  | `(cl% (fun $xs:ident* => $body:term)) => do
    let mut fn ← `(($body : Code))
    for x in xs.reverse do fn ← `(fun ($x : Code) => $fn)
    let e ← elabTermEnsuringType fn none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    lambdaTelescope e fun vars b => do
      let b ← zetaReduce b (zetaDelta := false)
      vars.foldrM (fun x t => abstractCode x.fvarId! t) b

namespace Code

def ofDim (u : Dim) : Code := data (.dim u)
def ofBit (i : Bool) : Code := data (.bit i)
def ofNat (n : Nat) : Code := data (.nat n)
def ofTree (t : Tree) : Code := data (.tree t)

def onDim (f : Dim → Code) : Code := un fun
  | .dim u => f u
  | _ => I

def onBit (f : Bool → Code) : Code := un fun
  | .bit b => f b
  | _ => I

def onNat (f : Nat → Code) : Code := un fun
  | .nat n => f n
  | _ => I

def onTree (f : Tree → Code) : Code := un fun
  | .tree t => f t
  | _ => I

@[simp] theorem onDim_app (f : Dim → Code) (u : Dim) :
    onDim f •ₐ ofDim u = f u := by simp [onDim, ofDim]

@[simp] theorem onBit_app (f : Bool → Code) (b : Bool) :
    onBit f •ₐ ofBit b = f b := by simp [onBit, ofBit]

@[simp] theorem onNat_app (f : Nat → Code) (n : Nat) :
    onNat f •ₐ ofNat n = f n := by simp [onNat, ofNat]

@[simp] theorem onTree_app (f : Tree → Code) (t : Tree) :
    onTree f •ₐ ofTree t = f t := by simp [onTree, ofTree]

@[simp] theorem ofDim_inj {u v : Dim} : ofDim u = ofDim v ↔ u = v := by simp [ofDim]
@[simp] theorem ofBit_inj {i j : Bool} : ofBit i = ofBit j ↔ i = j := by simp [ofBit]
@[simp] theorem ofNat_inj {m n : Nat} : ofNat m = ofNat n ↔ m = n := by simp [ofNat]
@[simp] theorem ofTree_inj {s t : Tree} : ofTree s = ofTree t ↔ s = t := by simp [ofTree]

def dimComp : Code := onDim fun u => onDim fun v => ofDim (u ≫ᵈ v)
def dimLift : Code := onDim fun u => ofDim u.lift
def dimFace : Code := onNat fun c => onBit fun i => ofDim (Dim.face c i)
def dimIns : Code := onNat fun c => ofDim (Dim.ins c)
def dimCut : Code := onDim fun v => onNat fun c => onNat fun d => ofDim (v.cut c d)

def treeAct : Code := onTree fun t => onDim fun v => ofTree (t.act v)
def treeSel : Code := onNat fun c => onTree fun s => onTree fun t => ofTree (.sel c s t)
def treeArr : Code := onTree fun s => onTree fun t => ofTree (.arr s t)
def treeBlk : Code := onTree fun t => ofTree (.blk t)

@[simp] theorem dimComp_app (u v : Dim) :
    dimComp •ₐ ofDim u •ₐ ofDim v = ofDim (u ≫ᵈ v) := by simp [dimComp]

@[simp] theorem dimLift_app (u : Dim) :
    dimLift •ₐ ofDim u = ofDim u.lift := onDim_app ..

@[simp] theorem dimFace_app (c : Nat) (i : Bool) :
    dimFace •ₐ ofNat c •ₐ ofBit i = ofDim (Dim.face c i) := by simp [dimFace]

@[simp] theorem dimIns_app (c : Nat) :
    dimIns •ₐ ofNat c = ofDim (Dim.ins c) := onNat_app ..

@[simp] theorem dimCut_app (v : Dim) (c d : Nat) :
    dimCut •ₐ ofDim v •ₐ ofNat c •ₐ ofNat d = ofDim (v.cut c d) := by simp [dimCut]

@[simp] theorem treeAct_app (t : Tree) (v : Dim) :
    treeAct •ₐ ofTree t •ₐ ofDim v = ofTree (t.act v) := by simp [treeAct]

@[simp] theorem treeSel_app (c : Nat) (s t : Tree) :
    treeSel •ₐ ofNat c •ₐ ofTree s •ₐ ofTree t = ofTree (.sel c s t) := by simp [treeSel]

@[simp] theorem treeArr_app (s t : Tree) :
    treeArr •ₐ ofTree s •ₐ ofTree t = ofTree (.arr s t) := by simp [treeArr]

@[simp] theorem treeBlk_app (t : Tree) :
    treeBlk •ₐ ofTree t = ofTree (.blk t) := onTree_app ..

def ite : Code := onBit fun b => if b then K •ₐ I else K

@[simp] theorem ite_false (x y : Code) :
    ite •ₐ ofBit false •ₐ x •ₐ y = x := by simp [ite]

@[simp] theorem ite_true (x y : Code) :
    ite •ₐ ofBit true •ₐ x •ₐ y = y := by simp [ite]

def dimCase : Code := onDim fun u => onNat fun c =>
  match u c with
  | .inl b => cl% (fun f _g => f •ₐ ofBit b)
  | .inr d => cl% (fun _f g => g •ₐ ofNat d)

theorem dimCase_app (u : Dim) (c : Nat) (f g : Code) :
    dimCase •ₐ ofDim u •ₐ ofNat c •ₐ f •ₐ g =
      match u c with
      | .inl b => f •ₐ ofBit b
      | .inr d => g •ₐ ofNat d := by
  cases h : u c <;> simp [dimCase, h]

@[simp] theorem dimCase_inl {u : Dim} {c : Nat} {i : Bool} (h : u c = .inl i) (f g : Code) :
    dimCase •ₐ ofDim u •ₐ ofNat c •ₐ f •ₐ g = f •ₐ ofBit i := by
  rw [dimCase_app, h]

@[simp] theorem dimCase_inr {u : Dim} {c d : Nat} (h : u c = .inr d) (f g : Code) :
    dimCase •ₐ ofDim u •ₐ ofNat c •ₐ f •ₐ g = g •ₐ ofNat d := by
  rw [dimCase_app, h]

end Code
end FomegaCollapse
