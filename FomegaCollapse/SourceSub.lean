import FomegaCollapse.Source

namespace FomegaCollapse

variable {V W Z : List Kind} {j k : Kind}

def KSub.identity : KSub V V := fun ⦃_⦄ x => .var x
def KRen.toSub (r : KRen V W) : KSub V W := fun ⦃_⦄ x => .var (r x)

namespace Con

theorem ren_ren (a : Con V k) (r : KRen V W) (s : KRen W Z) :
    (a.ren r).ren s = a.ren (fun ⦃_⦄ x => s (r x)) := by
  induction a generalizing W Z with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => simp only [ren, ih, jh]
  | lam a ih | all _ a ih =>
    simp only [ren, ih]
    congr 2
    funext i x
    cases x <;> rfl

theorem ren_sub (a : Con V k) (r : KRen V W) (s : KSub W Z) :
    (a.ren r).sub s = a.sub (fun ⦃_⦄ x => s (r x)) := by
  induction a generalizing W Z with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => simp only [ren, sub, ih, jh]
  | lam a ih | all _ a ih =>
    simp only [ren, sub, ih]
    congr 2
    funext i x
    cases x <;> rfl

theorem sub_ren (a : Con V k) (s : KSub V W) (r : KRen W Z) :
    (a.sub s).ren r = a.sub (fun ⦃_⦄ x => (s x).ren r) := by
  induction a generalizing W Z with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => simp only [ren, sub, ih, jh]
  | lam a ih | all _ a ih =>
    simp only [ren, sub, ih]
    congr 2
    funext i x
    cases x with
    | top => rfl
    | old x =>
      simp only [KSub.lift, ren_ren]
      rfl

theorem sub_wk (a : Con V k) (s : KSub V W) (j : Kind) :
    (a.ren KRen.wk).sub (s.lift j) = (a.sub s).ren KRen.wk := by
  rw [ren_sub, sub_ren]
  rfl

theorem sub_sub (a : Con V k) (s : KSub V W) (t : KSub W Z) :
    (a.sub s).sub t = a.sub (fun ⦃_⦄ x => (s x).sub t) := by
  induction a generalizing W Z with
  | var => rfl
  | ap f x ih jh | arr f x ih jh => simp only [sub, ih, jh]
  | lam a ih | all _ a ih =>
    simp only [sub, ih]
    congr 2
    funext i x
    cases x with
    | top => rfl
    | old x => exact sub_wk (s x) t _

@[simp] theorem sub_id (a : Con V k) : a.sub KSub.identity = a := by
  have h (W : List Kind) (j : Kind) :
      KSub.lift (V := W) KSub.identity j = KSub.identity := by
    funext i x
    cases x <;> rfl
  induction a <;> simp_all only [sub, KSub.identity]

theorem ren_eq_sub (a : Con V k) (r : KRen V W) : a.ren r = a.sub r.toSub := by
  rw [← sub_id (a.ren r), ren_sub]
  rfl

@[simp] theorem open_wk (a : Con V k) (b : Con V j) :
    (a.ren KRen.wk).openAt b = a := by
  rw [openAt, ren_sub]
  exact sub_id a

theorem sub_open (a : Con (j :: V) k) (b : Con V j) (s : KSub V W) :
    (a.openAt b).sub s = (a.sub (s.lift j)).openAt (b.sub s) := by
  rw [openAt, openAt, sub_sub, sub_sub]
  congr 1
  funext i x
  cases x with
  | top => rfl
  | old x => exact (open_wk (s x) (b.sub s)).symm

theorem Conv.sub {a b : Con V k} (h : Conv a b) (s : KSub V W) :
    Conv (a.sub s) (b.sub s) := by
  induction h generalizing W with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih s)
  | trans _ _ ih jh => exact .trans (ih s) (jh s)
  | ap _ _ ih jh => exact .ap (ih s) (jh s)
  | lam _ ih => exact .lam (ih (s.lift _))
  | arr _ _ ih jh => exact .arr (ih s) (jh s)
  | all _ ih => exact .all (ih (s.lift _))
  | beta a b =>
    rw [sub_open]
    exact .beta _ _

theorem Conv.ren {a b : Con V k} (h : Conv a b) (r : KRen V W) :
    Conv (a.ren r) (b.ren r) := by
  rw [ren_eq_sub, ren_eq_sub]
  exact h.sub r.toSub

theorem sub_congr (a : Con V k) {s t : KSub V W} (h : ∀ ⦃i⦄ (x : KVar V i), Conv (s x) (t x)) :
    Conv (a.sub s) (a.sub t) := by
  induction a generalizing W with
  | var x => exact h x
  | ap _ _ ih jh => exact .ap (ih h) (jh h)
  | arr _ _ ih jh => exact .arr (ih h) (jh h)
  | lam a ih =>
    apply Conv.lam
    apply ih
    intro i x
    cases x with
    | top => exact .refl _
    | old y => exact (h y).ren KRen.wk
  | all _ a ih =>
    apply Conv.all
    apply ih
    intro i x
    cases x with
    | top => exact .refl _
    | old y => exact (h y).ren KRen.wk

end Con

theorem OCtx.sub_wk (Γ : OCtx V) (s : KSub V W) (j : Kind) :
    (OCtx.wk Γ j).map (Con.sub (s.lift j)) = OCtx.wk (Γ.map (Con.sub s)) j := by
  simp only [OCtx.wk, List.map_map, Function.comp_def, Con.sub_wk]

variable {Γ : OCtx V} {t : Tm} {a : Con V .star}

/-- Changing all free constructors preserves the exact untyped term. -/
theorem Omega.sub (h : Omega Γ t a) (s : KSub V W) :
    Omega (Γ.map (Con.sub s)) t (a.sub s) := by
  induction h generalizing W with
  | var e => exact .var (by simp [List.getElem?_map, e])
  | ap _ _ ih jh => exact .ap (ih s) (jh s)
  | lam _ ih => exact .lam (ih s)
  | gen _ ih =>
    apply Omega.gen
    simpa only [OCtx.sub_wk] using ih (s.lift _)
  | inst b _ ih =>
    rw [Con.sub_open]
    exact .inst (b.sub s) (ih s)
  | conv _ e ih => exact .conv (ih s) (e.sub s)

theorem Omega.ren (h : Omega Γ t a) (r : KRen V W) :
    Omega (Γ.map (Con.ren r)) t (a.ren r) := by
  have eq : @Con.ren V W .star r = Con.sub r.toSub := by
    funext A
    exact A.ren_eq_sub r
  rw [eq]
  exact h.sub r.toSub

theorem Omega.wk (h : Omega Γ t a) (j : Kind) :
    Omega (OCtx.wk Γ j) t (a.ren KRen.wk) := h.ren KRen.wk

end FomegaCollapse
