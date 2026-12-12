import FomegaCollapse.SpineBound
import FomegaCollapse.Confluence

/-! Computing and characterizing the unique β-normal constructor. -/

namespace FomegaCollapse

variable {V : List Kind} {k : Kind} {r : Nat} {A B : Con V k}

theorem Con.Par.fits (p : A.Par B) (h : A.Fits r) : B.Fits r := by
  induction p with
  | var => exact h
  | ap _ _ ih jh | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | lam _ ih | all _ ih => exact ⟨h.1,ih h.2⟩
  | beta _ _ ih jh => exact (ih h.1.2).sub (KSub.Fits.first (jh h.2))

theorem Con.Steps.fits (p : A.Steps B) (h : A.Fits r) : B.Fits r := by
  induction p with
  | refl => exact h
  | tail _ s ih => exact s.fits ih

theorem Con.Par.stationary (p : A.Par B) (h : Spine.Safe 0 A) : A = B := by
  induction p with
  | var => rfl
  | ap _ _ ih jh => rw [ih h.1,jh h.2.1]
  | lam _ ih | all _ ih => rw [ih h]
  | arr _ _ ih jh => rw [ih h.1,jh h.2]
  | beta => exact (Nat.not_succ_le_zero _ (Nat.max_le.mp (h.2.2 trivial)).1).elim

theorem Con.Steps.stationary (p : A.Steps B) (h : Spine.Safe 0 A) : A = B := by
  induction p with
  | refl => rfl
  | tail _ s ih => exact ih.trans (s.stationary (ih ▸ h))

namespace Spine

/-- A syntactic bound on the order of redexes. -/
def ceiling : {V : List Kind} → {k : Kind} → Con V k → Nat
  | _, _, .var _ => 0
  | _, _, .ap (j:=i) (k:=k) f x =>
    max (Kind.arr i k).order (max (ceiling f) (ceiling x))
  | _, _, .lam a => ceiling a
  | _, _, .arr a b => max (ceiling a) (ceiling b)
  | _, _, .all _ a => ceiling a

theorem safe_ceiling (t : Con V k) (h : ceiling t ≤ r) : Safe r t := by
  induction t with
  | var => trivial
  | ap _ _ ih jh =>
    obtain ⟨hf,e⟩ := Nat.max_le.mp h
    obtain ⟨e₁,e₂⟩ := Nat.max_le.mp e
    exact ⟨ih e₁,jh e₂,fun _ => hf⟩
  | lam _ ih | all _ _ ih => exact ih h
  | arr _ _ ih jh =>
    obtain ⟨e₁,e₂⟩ := Nat.max_le.mp h
    exact ⟨ih e₁,jh e₂⟩

def descend : Nat → Con V k → Con V k
  | 0, t => t
  | d+1, t => descend d (pass d t)

theorem descend_spec (h : Safe r A) :
    A.Conv (descend r A) ∧ Safe 0 (descend r A) ∧
      height (descend r A) ≤ tower r (height A) := by
  induction r generalizing A with
  | zero => exact ⟨.refl _,h,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨p,q,e,_⟩ := pass_spec A h
    obtain ⟨g,f,w⟩ := ih q
    rw [← tower_push]
    exact ⟨p.trans g,f,Nat.le_trans w (tower_mono _ e)⟩

def nf (t : Con V k) : Con V k := descend (ceiling t) t

theorem conv_nf (A : Con V k) : A.Conv (nf A) :=
  (descend_spec (safe_ceiling A (Nat.le_refl _))).1

theorem normal_nf (A : Con V k) : Safe 0 (nf A) :=
  (descend_spec (safe_ceiling A (Nat.le_refl _))).2.1

theorem reduces_nf (A : Con V k) : A.Steps (nf A) := by
  obtain ⟨t,h,g⟩ := (conv_nf A).join
  rw [g.stationary (normal_nf A)]
  exact h

theorem normal_unique (h : A.Conv B) (ha : Safe 0 A) (hb : Safe 0 B) : A = B := by
  obtain ⟨_,p,q⟩ := h.join
  exact (p.stationary ha).trans (q.stationary hb).symm

theorem nf_unique (h : A.Conv B) (hb : Safe 0 B) : nf A = B :=
  normal_unique ((conv_nf A).symm.trans h) (normal_nf A) hb

theorem conv_iff_nf : A.Conv B ↔ nf A = nf B := by
  constructor
  · intro h
    exact nf_unique (h.trans (conv_nf B)) (normal_nf B)
  · intro h
    exact (conv_nf A).trans (h.symm ▸ (conv_nf B).symm)

theorem nf_eq (h : A.Conv B) : nf A = nf B := conv_iff_nf.mp h

theorem nf_of_safe (h : Safe 0 A) : nf A = A := nf_unique (.refl _) h

@[simp] theorem nf_nf (A : Con V k) : nf (nf A) = nf A :=
  nf_of_safe (normal_nf A)

@[simp] theorem nf_arr (A B : Con V .star) :
    nf (.arr A B) = .arr (nf A) (nf B) :=
  nf_unique (.arr (conv_nf A) (conv_nf B)) ⟨normal_nf A,normal_nf B⟩

@[simp] theorem nf_all (i : Kind) (A : Con (i :: V) .star) :
    nf (.all i A) = .all i (nf A) :=
  nf_unique (.all (conv_nf A)) (normal_nf A)

@[simp] theorem nf_lam {i : Kind} (A : Con (i :: V) k) :
    nf (.lam A) = .lam (nf A) :=
  nf_unique (.lam (conv_nf A)) (normal_nf A)

@[simp] theorem nf_ren {W : List Kind} (A : Con V k) (ρ : KRen V W) :
    nf (A.ren ρ) = (nf A).ren ρ :=
  nf_unique ((conv_nf A).ren ρ) ((normal_nf A).ren ρ)

theorem nf_fits (h : A.Fits r) : (nf A).Fits r := (reduces_nf A).fits h

theorem nf_height (h : Safe r A) : height (nf A) ≤ tower r (height A) := by
  obtain ⟨e,p,l⟩ := descend_spec h
  rw [nf_unique e p]
  exact l

@[simp] theorem value_nf (A : Con V .star) : value (nf A) = value A :=
  (value_conv (conv_nf A)).symm

end Spine
end FomegaCollapse
