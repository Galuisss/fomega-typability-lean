import FomegaCollapse.Target
import FomegaCollapse.SourceSub

/-! Saturating first-order variables recovers constructor applications in
the source syntax. Opening a slot by a projection uses exactly the source β rule. -/

namespace FomegaCollapse.Target

def arity : Nat → Kind
  | 0 => .star
  | n+1 => .arr .star (arity n)

theorem arity_le (n : Nat) : (arity n).order ≤ 1 := by
  induction n with
  | zero => decide
  | succ n ih => simp [arity, Kind.order, ih]

abbrev Names (V : World) (K : List Kind) := ∀ ⦃n⦄, V n → KVar K (arity n)

variable {V W : World} {K L : List Kind} {n k : Nat}

def Names.up (r : Names V K) (n : Nat) : Names (Next V n) (arity n :: K)
  | _, .old x => .old (r x)
  | _, .top => .top

def sat : {n : Nat} → Con K (arity n) → (Fin n → Con K .star) → Con K .star
  | 0, f, _ => f
  | n+1, f, a => sat (n := n) (.ap f (a 0)) (fun i => a i.succ)

theorem sat_ren (r : KRen K L) (f : Con K (arity n)) (a : Fin n → Con K .star) :
    (sat f a).ren r = sat (f.ren r) (fun i => (a i).ren r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sat, sat, ih]; rfl

theorem sat_sub (s : KSub K L) (f : Con K (arity n)) (a : Fin n → Con K .star) :
    (sat f a).sub s = sat (f.sub s) (fun i => (a i).sub s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sat, sat, ih]; rfl

theorem sat_conv (a b : Con K (arity n)) (f g : Fin n → Con K .star)
    (h : Con.Conv a b) (e : ∀ i, Con.Conv (f i) (g i)) :
    Con.Conv (sat a f) (sat b g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih _ _ (fun i => f i.succ) (fun i => g i.succ)
      (.ap h (e 0)) (fun i => e i.succ)

def read : {V : World} → {K : List Kind} → Names V K → Ty V → Con K .star
  | _, _, r, .app x a => sat (.var (r x)) (fun i => read r (a i))
  | _, _, r, .arr A B => .arr (read r A) (read r B)
  | _, _, r, .all k A => .all (arity k) (read (r.up k) A)

theorem read_ren (p : Names V K) (q : Names W L) (r : Ren V W) (s : KRen K L)
    (e : ∀ ⦃n⦄ (x : V n), s (p x) = q (r x)) (A : Ty V) :
    (read p A).ren s = read q (A.ren r) := by
  induction A generalizing W K L with
  | app x a ih =>
    simp only [read, Ty.ren, sat_ren, Con.ren, e, fun i => ih i p q r s e]
  | arr A B ih jh => simp only [read, Ty.ren, Con.ren, ih p q r s e, jh p q r s e]
  | all j A ih =>
    simp only [read, Ty.ren, Con.ren]
    congr 1
    apply ih
    intro n x
    cases x <;> simp [Ren.lift, Names.up, KRen.lift, e]

def project (K : List Kind) : Bool → Con K (arity 2)
  | false => .lam (.lam (.var (.old .top)))
  | true => .lam (.lam (.var .top))

theorem project_beta (b : Bool) (a : Fin 2 → Con K .star) :
    Con.Conv (sat (project K b) a) (a (if b then 1 else 0)) := by
  change Con.Conv (.ap (.ap (project K b) (a 0)) (a 1)) _
  cases b
  · refine .trans (.ap (Con.Conv.beta _ _) (.refl _)) ?_
    have e := Con.Conv.beta ((a 0).ren (KRen.wk (j := .star))) (a 1)
    rw [Con.open_wk] at e
    exact e
  · refine .trans (.ap (Con.Conv.beta _ _) (.refl _)) ?_
    exact Con.Conv.beta (.var .top) (a 1)

inductive Image (r : Names V K) : {n : Nat} → Tpl V n → Con K (arity n) → Prop where
  | atom {i : Nat} (x : V i) : Image r (Tpl.atom x) (.var (r x))
  | prj (b : Bool) : Image r (Pick.tpl (.inl b)) (project _ b)

theorem Image.sat {r : Names V K} {t : Tpl V n} {c : Con K (arity n)}
    (h : Image r t c) (a : Fin n → Ty V) :
    Con.Conv (Target.sat c (fun i => read r (a i))) (read r (Tpl.run t a)) := by
  cases h with
  | atom x => exact .refl _
  | prj b =>
    have hb := project_beta b (fun i => read r (a i))
    cases b <;> exact hb

theorem Image.wk {r : Names V K} {t : Tpl V n} {c : Con K (arity n)}
    (h : Image r t c) (k : Nat) :
    Image (r.up k) (t.ren (Ren.slots Ren.wk n)) (c.ren KRen.wk) := by
  cases h with
  | atom x => rw [Tpl.atom_ren]; exact Image.atom (Next.old x)
  | prj b =>
    rw [Pick.tpl_ren]
    cases b <;> exact Image.prj _

theorem read_sub (p : Names V K) (q : Names W L) (r : Sub V W) (s : KSub K L)
    (e : ∀ ⦃n⦄ (x : V n), Image q (r x) (s (p x))) (A : Ty V) :
    Con.Conv ((read p A).sub s) (read q (A.sub r)) := by
  induction A generalizing W K L with
  | app x a ih =>
    rw [read, Ty.sub, sat_sub, Con.sub]
    exact .trans (sat_conv _ _ _ _ (.refl _) (fun i => ih i p q r s e))
      ((e x).sat _)
  | arr A B ih jh => exact .arr (ih p q r s e) (jh p q r s e)
  | all j A ih =>
    refine .all (ih _ _ _ _ ?_)
    intro n x
    cases x with
    | old x => exact (e x).wk j
    | top => exact Image.atom Next.top

def instArg (r : Names V K) : Pick V → Con K (arity 2)
  | .inl b => project K b
  | .inr x => .var (r x)

theorem Mini.toOmega {Γ : Ctx V} {m : Tm} {A : Ty V}
    (h : Mini Γ m A) (r : Names V K) :
    Omega (Γ.map (read r)) m (read r A) := by
  induction h generalizing K with
  | var h => exact .var (by simp [List.getElem?_map, h])
  | ap _ _ ih jh => exact .ap (ih r) (jh r)
  | lam _ _ ih => exact .lam (ih r)
  | gen _ ih =>
    apply Omega.gen
    have e (T : Ty _) := read_ren r (r.up 2) Ren.wk KRen.wk (by intros; rfl) T
    simpa only [Ctx.wk, OCtx.wk, List.map_map, Function.comp_def, e] using ih (r.up 2)
  | inst x _ ih =>
    refine .conv (.inst (instArg r x) (ih r)) ?_
    apply read_sub (r.up 2) r (Sub.openAt (Pick.tpl x)) (KSub.first (instArg r x))
    intro i y
    cases y with
    | old y => exact Image.atom _
    | top =>
      cases x with
      | inl b => exact Image.prj b
      | inr y => exact Image.atom y

def singletonNames : Names OnlyBase [.star]
  | _, .b => .top

end FomegaCollapse.Target
