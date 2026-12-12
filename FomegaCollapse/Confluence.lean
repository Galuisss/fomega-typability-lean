import FomegaCollapse.SourceSub

/-! Church–Rosser for intrinsically kinded constructors. Parallel reduction
has a common target given by the complete development of its source. -/

namespace FomegaCollapse.Con

inductive Par : {V : List Kind} → {k : Kind} → Con V k → Con V k → Prop where
  | var {V k} (x : KVar V k) : Par (.var x) (.var x)
  | ap {V i k} {f g : Con V (.arr i k)} {a b : Con V i} :
      Par f g → Par a b → Par (.ap f a) (.ap g b)
  | lam {V i k} {a b : Con (i :: V) k} : Par a b → Par (.lam a) (.lam b)
  | arr {V} {a b c d : Con V .star} :
      Par a b → Par c d → Par (.arr a c) (.arr b d)
  | all {V i} {a b : Con (i :: V) .star} : Par a b → Par (.all i a) (.all i b)
  | beta {V i k} {a b : Con (i :: V) k} {x y : Con V i} :
      Par a b → Par x y → Par (.ap (.lam a) x) (b.openAt y)

variable {V W : List Kind} {i k j : Kind} {A B C D : Con V k}

theorem Par.refl (a : Con V k) : Par a a := by
  induction a with
  | var x => exact .var x
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ih => exact .lam ih
  | arr _ _ ih jh => exact .arr ih jh
  | all _ _ ih => exact .all ih

theorem Par.conv (h : Par A B) : Conv A B := by
  induction h with
  | var x => exact .refl _
  | ap _ _ ih jh => exact .ap ih jh
  | lam _ ih => exact .lam ih
  | arr _ _ ih jh => exact .arr ih jh
  | all _ ih => exact .all ih
  | beta _ _ ih jh => exact .trans (.ap (.lam ih) jh) (.beta _ _)

private theorem open_ren (a : Con (i :: V) k) (x : Con V i) (r : KRen V W) :
    (a.openAt x).ren r = (a.ren (r.lift i)).openAt (x.ren r) := by
  rw [ren_eq_sub, sub_open, ren_eq_sub a, ren_eq_sub x]
  have e : r.toSub.lift i = (r.lift i).toSub := by
    funext j y
    cases y <;> rfl
  rw [e]

theorem Par.ren (h : Par A B) (r : KRen V W) : Par (A.ren r) (B.ren r) := by
  induction h generalizing W with
  | var x => exact .var _
  | ap _ _ ih jh => exact .ap (ih r) (jh r)
  | lam _ ih => exact .lam (ih (r.lift _))
  | arr _ _ ih jh => exact .arr (ih r) (jh r)
  | all _ ih => exact .all (ih (r.lift _))
  | beta _ _ ih jh =>
    rw [open_ren]
    exact .beta (ih (r.lift _)) (jh r)

private theorem lift_par {s t : KSub V W} (e : ∀ ⦃l⦄ (x : KVar V l), Par (s x) (t x))
    (i : Kind) : ∀ ⦃l⦄ (x : KVar (i :: V) l), Par (s.lift i x) (t.lift i x) := by
  intro l x
  cases x with
  | top => exact .var _
  | old x => exact (e x).ren KRen.wk

theorem Par.sub (h : Par A B) {s t : KSub V W} (e : ∀ ⦃l⦄ (x : KVar V l), Par (s x) (t x)) :
    Par (A.sub s) (B.sub t) := by
  induction h generalizing W with
  | var x => exact e x
  | ap _ _ ih jh => exact .ap (ih e) (jh e)
  | lam _ ih => exact .lam (ih (lift_par e _))
  | arr _ _ ih jh => exact .arr (ih e) (jh e)
  | all _ ih => exact .all (ih (lift_par e _))
  | beta _ _ ih jh =>
    rw [sub_open]
    exact .beta (ih (lift_par e _)) (jh e)

theorem Par.openAt {a b : Con (i :: V) k} {x y : Con V i} (h : Par a b) (e : Par x y) :
    Par (a.openAt x) (b.openAt y) := by
  apply h.sub
  intro l z
  cases z with
  | top => exact e
  | old w => exact .var w

def develop : {V : List Kind} → {k : Kind} → Con V k → Con V k
  | _, _, .var x => .var x
  | _, _, .ap (.lam a) b => (develop a).openAt (develop b)
  | _, _, .ap f b => .ap (develop f) (develop b)
  | _, _, .lam a => .lam (develop a)
  | _, _, .arr a b => .arr (develop a) (develop b)
  | _, _, .all i a => .all i (develop a)

theorem Par.triangle (h : Par A B) : Par B A.develop := by
  induction h with
  | var x => exact .var x
  | @ap V i k f g a b hf _ ih jh =>
    cases f with
    | var x => exact .ap ih jh
    | ap => exact .ap ih jh
    | lam l =>
      cases hf
      rw [develop] at ih
      cases ih with
      | lam h => exact .beta h jh
  | lam _ ih => exact .lam ih
  | arr _ _ ih jh => exact .arr ih jh
  | all _ ih => exact .all ih
  | beta _ _ ih jh => exact ih.openAt jh

theorem Par.diamond (h : Par A B) (g : Par A C) : ∃ t, Par B t ∧ Par C t :=
  ⟨A.develop,h.triangle,g.triangle⟩

/-- Reflexive transitive closure of parallel contraction. -/
inductive Steps (A : Con V k) : Con V k → Prop where
  | refl : Steps A A
  | tail {B C : Con V k} : Steps A B → Par B C → Steps A C

theorem Par.steps (h : Par A B) : Steps A B := .tail .refl h

theorem Steps.trans (p : Steps A B) (q : Steps B C) : Steps A C := by
  induction q with
  | refl => exact p
  | tail _ h ih => exact ih.tail h

theorem Steps.conv (p : Steps A B) : Conv A B := by
  induction p with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans h.conv

theorem Steps.map (p : Steps A B) (F : Con V k → Con W j)
    (h : ∀ ⦃x y⦄, Par x y → Par (F x) (F y)) : Steps (F A) (F B) := by
  induction p with
  | refl => exact .refl
  | tail _ q ih => exact ih.tail (h q)

theorem Steps.ap {f g : Con V (.arr i k)} {x y : Con V i}
    (p : Steps f g) (q : Steps x y) : Steps (.ap f x) (.ap g y) :=
  (p.map (fun z => z.ap x) (fun _ _ h => .ap h (.refl _))).trans
    (q.map (fun z => g.ap z) (fun _ _ h => .ap (.refl _) h))

theorem Steps.arr {a b c d : Con V .star}
    (p : Steps a b) (q : Steps c d) : Steps (.arr a c) (.arr b d) :=
  (p.map (fun z => z.arr c) (fun _ _ h => .arr h (.refl _))).trans
    (q.map (fun z => b.arr z) (fun _ _ h => .arr (.refl _) h))

theorem Steps.strip (p : Steps A B) (q : Par A C) : ∃ t, Par B t ∧ Steps C t := by
  induction p with
  | refl => exact ⟨_,q,.refl⟩
  | tail _ h ih =>
    obtain ⟨_,h₁,h₂⟩ := ih
    obtain ⟨t,g₁,g₂⟩ := h.diamond h₁
    exact ⟨t,g₁,h₂.tail g₂⟩

theorem Steps.confluent (p : Steps A B) (q : Steps A C) : ∃ t, Steps B t ∧ Steps C t := by
  induction p with
  | refl => exact ⟨_,q,.refl⟩
  | tail _ h ih =>
    obtain ⟨_,h₁,h₂⟩ := ih
    obtain ⟨t,g₁,g₂⟩ := h₁.strip h
    exact ⟨t,g₂,h₂.tail g₁⟩

/-- Any convertible constructors have a common reduct. -/
theorem Conv.join (h : Conv A B) : ∃ t, Steps A t ∧ Steps B t := by
  induction h with
  | refl => exact ⟨_,.refl,.refl⟩
  | symm _ ih =>
    obtain ⟨t,e,f⟩ := ih
    exact ⟨t,f,e⟩
  | trans _ _ ih jh =>
    obtain ⟨_,e,f⟩ := ih
    obtain ⟨_,g,h⟩ := jh
    obtain ⟨t,p,q⟩ := f.confluent g
    exact ⟨t,e.trans p,h.trans q⟩
  | ap _ _ ih jh =>
    obtain ⟨_,e,f⟩ := ih
    obtain ⟨_,g,h⟩ := jh
    exact ⟨_,e.ap g,f.ap h⟩
  | arr _ _ ih jh =>
    obtain ⟨_,e,f⟩ := ih
    obtain ⟨_,g,h⟩ := jh
    exact ⟨_,e.arr g,f.arr h⟩
  | lam _ ih =>
    obtain ⟨_,e,f⟩ := ih
    exact ⟨_,e.map .lam (fun _ _ h => .lam h),f.map .lam (fun _ _ h => .lam h)⟩
  | all _ ih =>
    obtain ⟨_,e,f⟩ := ih
    exact ⟨_,e.map (.all _) (fun _ _ h => .all h),f.map (.all _) (fun _ _ h => .all h)⟩
  | beta a b => exact ⟨_,(Par.beta (.refl a) (.refl b)).steps,.refl⟩

theorem Steps.arr_shape {a b t : Con V .star} (h : Steps (.arr a b) t) :
    ∃ u v, t = .arr u v ∧ Steps a u ∧ Steps b v := by
  induction h with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | tail _ q ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := ih
    cases q with
    | arr p q => exact ⟨_,_,rfl,hu.tail p,hv.tail q⟩

theorem Steps.all_shape {a : Con (i :: V) .star} {t : Con V .star} (h : Steps (.all i a) t) :
    ∃ u, t = .all i u ∧ Steps a u := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ q ih =>
    obtain ⟨u,rfl,hu⟩ := ih
    cases q with
    | all p => exact ⟨_,rfl,hu.tail p⟩

theorem Conv.arr_inj {A B C D : Con V .star}
    (h : Conv (.arr A B) (.arr C D)) : Conv A C ∧ Conv B D := by
  obtain ⟨_,e,f⟩ := h.join
  obtain ⟨_,_,rfl,p,q⟩ := e.arr_shape
  obtain ⟨_,_,eq,g,l⟩ := f.arr_shape
  cases eq
  exact ⟨p.conv.trans g.conv.symm,q.conv.trans l.conv.symm⟩

theorem Conv.arr_all {A B : Con V .star} {C : Con (i :: V) .star}
    (h : Conv (.arr A B) (.all i C)) : False := by
  obtain ⟨_,e,f⟩ := h.join
  obtain ⟨_,_,rfl,_⟩ := e.arr_shape
  obtain ⟨_,eq,_⟩ := f.all_shape
  cases eq

theorem Conv.all_kind {A : Con (i :: V) .star} {B : Con (j :: V) .star}
    (h : Conv (.all i A) (.all j B)) : i = j := by
  obtain ⟨_,e,f⟩ := h.join
  obtain ⟨_,rfl,_⟩ := e.all_shape
  obtain ⟨_,eq,_⟩ := f.all_shape
  cases eq
  rfl

theorem Conv.all_inj {A B : Con (i :: V) .star}
    (h : Conv (.all i A) (.all i B)) : Conv A B := by
  obtain ⟨_,e,f⟩ := h.join
  obtain ⟨_,rfl,p⟩ := e.all_shape
  obtain ⟨_,eq,q⟩ := f.all_shape
  cases eq
  exact p.conv.trans q.conv.symm

end FomegaCollapse.Con
