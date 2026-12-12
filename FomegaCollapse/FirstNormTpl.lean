import FomegaCollapse.FirstNormRead

/-! A constructor of kind arity n is observed on n new ground variables.
Only saturated calls are compared, so functional η-conversion is unnecessary. -/
namespace FomegaCollapse.Target

variable {V W : World} {K L : List Kind} {n j : Nat}
  {p : Names V K} {t : Tpl V n} {c : Con K (arity n)}

/-- The normal form of the saturated application, with its variables left open. -/
def TplView (p : Names V K) (t : Tpl V n) (c : Con K (arity n)) : Prop :=
  Con.Conv (sat (c.ren (Template.wk n)) (fun i => .var (Template.hole i)))
    (read (Template.names p n) t)

theorem TplView.exists_of_fits (hp : p.Full) (hc : c.Fits 1) :
    ∃ t : Tpl V n, TplView p t c := by
  apply read_exists (Template.names_full hp n)
  exact sat_fits (hc.ren (Template.wk n)) (fun _ => Nat.zero_le 1)

theorem TplView.atom (p : Names V K) (x : V n) :
    TplView p (Tpl.atom x) (.var (p x)) := .refl _

theorem TplView.ren (h : TplView p t c) (q : Names W L) (r : Ren V W) (s : KRen K L)
    (e : ∀ ⦃i⦄ (x : V i), s (p x) = q (r x)) :
    TplView q (t.ren (Ren.slots r n)) (c.ren s) := by
  unfold TplView at h ⊢
  have h' := h.ren (Template.lift n s)
  have hr := read_ren (Template.names p n) (Template.names q n) (Ren.slots r n)
    (Template.lift n s) (by
      intro i x
      cases x with
      | old y => simp only [Template.names, Ren.slots, Template.lift_wk, e]
      | hole i => exact Template.lift_hole s i) t
  rw [sat_ren, hr, Con.ren_ren] at h'
  rw [Con.ren_ren]
  simpa only [Con.ren, Template.lift_wk, Template.lift_hole] using h'

theorem TplView.wk (h : TplView p t c) (j : Nat) :
    TplView (p.up j) (t.ren (Ren.slots Ren.wk n)) (c.ren KRen.wk) :=
  h.ren _ _ _ (by intros; rfl)

theorem TplView.sat (h : TplView p t c) (a : Fin n → Ty V) :
    Con.Conv (Target.sat c (fun i => read p (a i))) (read p (Tpl.run t a)) := by
  let s : KSub (Template.ext K n) K :=
    Template.fill KSub.identity (fun i => read p (a i))
  have h' := Con.Conv.sub h s
  have e := Template.read_ground (Template.names p n) p (Ground.plug a) s (by
      intro i x
      cases x with
      | old y => exact Template.fill_old KSub.identity _ (p y)
      | hole i => exact Template.fill_hole KSub.identity (fun i => read p (a i)) i) t
  rw [sat_sub, e, Con.ren_sub] at h'
  simp only [s, Template.fill_old, Con.sub, Template.fill_hole, Con.sub_id] at h'
  exact h'

theorem read_sub_view (p : Names V K) (q : Names W L) (r : Sub V W) (s : KSub K L)
    (e : ∀ ⦃i⦄ (x : V i), TplView q (r x) (s (p x))) (A : Ty V) :
    Con.Conv ((read p A).sub s) (read q (A.sub r)) := by
  induction A generalizing W K L with
  | app x a ih =>
    rw [read, Ty.sub, sat_sub, Con.sub]
    exact .trans (sat_conv _ _ _ _ (.refl _) (fun i => ih i p q r s e)) ((e x).sat _)
  | arr _ _ ih jh => exact .arr (ih p q r s e) (jh p q r s e)
  | all j _ ih =>
    refine .all (ih _ _ _ _ ?_)
    intro i x
    cases x with
    | old x => exact (e x).wk j
    | top => exact TplView.atom _ Next.top

theorem TplView.openAt (h : TplView p t c) (A : Ty (Next V n)) :
    Con.Conv ((read (p.up n) A).openAt c) (read p (A.sub (Sub.openAt t))) := by
  apply read_sub_view (p.up n) p _ (KSub.first c)
  intro i x
  cases x with
  | old y => exact TplView.atom p y
  | top => exact h

end FomegaCollapse.Target
