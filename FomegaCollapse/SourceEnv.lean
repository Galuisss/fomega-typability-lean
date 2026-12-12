import FomegaCollapse.SourceSub
import FomegaCollapse.FamTools

namespace FomegaCollapse

/-- The raw carrier of a kind. At a function kind the first argument
    selects a future world. Admissibility is imposed by the family. -/
def Val (T : Type) : Kind → Type
  | .star => T
  | .arr j k => Dim → Val T j → Val T k

instance valInhabited {T : Type} [Inhabited T] : ∀ k : Kind, Inhabited (Val T k)
  | .star => ⟨(default : T)⟩
  | .arr _ k => ⟨fun _ _ => (valInhabited k).default⟩

abbrev Env (T : Type) (V : List Kind) := ∀ ⦃k⦄, KVar V k → Val T k

variable {T : Type} {V W : List Kind} {j k : Kind}

def Env.cons (ρ : Env T V) (x : Val T j) : Env T (j :: V)
  | _, .top => x
  | _, .old y => ρ y

def Env.drop (σ : Env T (j :: V)) : Env T V :=
  fun ⦃_⦄ y => σ (.old y)

def Env.ren (ρ : Env T W) (r : KRen V W) : Env T V :=
  fun ⦃_⦄ y => ρ (r y)

@[simp] theorem Env.cons_top (ρ : Env T V) (x : Val T j) :
    ρ.cons x .top = x := rfl

@[simp] theorem Env.cons_old (ρ : Env T V) (x : Val T j) (y : KVar V k) :
    ρ.cons x (.old y) = ρ y := rfl

@[simp] theorem Env.drop_cons (ρ : Env T V) (x : Val T j) :
    (ρ.cons x).drop = ρ := rfl

@[simp] theorem Env.cons_eta (ρ : Env T (j :: V)) :
    ρ.drop.cons (ρ .top) = ρ := by
  funext i x
  cases x <;> rfl

def KVar.code : {V : List Kind} → {k : Kind} → KVar V k → Code
  | _, _, .top => Code.fst
  | _, _, .old x => Code.B •ₐ x.code •ₐ Code.snd

@[simp] theorem KVar.code_top (p q : Code) :
    (KVar.top (V := V) (k := k)).code •ₐ Code.pair p q = p := by simp [code]

@[simp] theorem KVar.code_old (x : KVar V k) (p : Code) :
    (KVar.old (j := j) x).code •ₐ p = x.code •ₐ (Code.snd •ₐ p) := by simp [code]

end FomegaCollapse
