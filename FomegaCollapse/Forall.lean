import FomegaCollapse.Pi
import FomegaCollapse.Observe

/-! Universal types. A challenge consists of a constructor and a test at
that constructor. The observation descends along shared realizers. -/

namespace FomegaCollapse.Form
open Code Fam
noncomputable section
variable {X : Type}

def allP (A : Fam X) (f : Dim → X → Form) : Fam (Dim → X → Point) :=
  A.pi (fun u x => (f u x).pos)

def allN (A : Fam X) (f : Dim → X → Form) : Fam (X × Point) :=
  A.sigma (fun u x => (f u x).neg)

def allRead (f : Dim → X → Form) (u : Dim) (g : Dim → X → Point) (n : X × Point) :
    Tree := (f u n.1).observe Dim.id (g Dim.id n.1) n.2

def all (A : Fam X) (f : Dim → X → Form) : Form where
  pos := (allP A f).pack
  core := (allN A f).pack
  read u p t := allRead f u ((allP A f).unpack u p) ((allN A f).unpack u t)

def allPosAt := cl% (fun f u x => fst •ₐ (f •ₐ u •ₐ x))
def allNegAt := cl% (fun f u x => negCode •ₐ (fst •ₐ (snd •ₐ (f •ₐ u •ₐ x))))

def allReadCode := cl% (fun f u g n =>
  observeCode •ₐ (f •ₐ u •ₐ (fst •ₐ n)) •ₐ ofDim Dim.id
    •ₐ (g •ₐ ofDim Dim.id •ₐ (fst •ₐ n)) •ₐ (snd •ₐ n))

def allCode := cl% (fun a f =>
  pair (piCode •ₐ a •ₐ (allPosAt •ₐ f))
    (pair (sigmaCode •ₐ a •ₐ (allNegAt •ₐ f)) (allReadCode •ₐ f)))

variable {A : Fam X} {f : Dim → X → Form} {a p : Code}

theorem pull_allP (hs : ∀ u, A.pull u = A) (f : Dim → X → Form) (u : Dim) :
    (allP A f).pull u = allP A (fun v => f (u ≫ᵈ v)) := by
  rw [allP, pull_pi, hs]; rfl

theorem pull_allN (hs : ∀ u, A.pull u = A) (f : Dim → X → Form) (u : Dim) :
    (allN A f).pull u = allN A (fun v => f (u ≫ᵈ v)) := by
  rw [allN, pull_sigma, hs]; rfl

theorem pull_all (hs : ∀ u, A.pull u = A) (f : Dim → X → Form) (u : Dim) :
    (all A f).pull u = all A (fun v => f (u ≫ᵈ v)) := by
  simp only [pull, all, ← pull_allP hs, ← pull_allN hs, pack_pull, unpack_pull]
  rfl

theorem Function.posDep (hf : Function A f p) :
    A.Dep (fun u x => (f u x).pos) (allPosAt •ₐ p) where
  valid := by
    intro u x r hx
    simpa only [allPosAt, B_app, C_app, S_app, K_app, I_app, pc] using (hf.app u hx).pos
  nat := by
    intro u v x hx
    rw [← hf.nat u v hx, pull_pos]

theorem Function.negDep (hf : Function A f p) :
    A.Dep (fun u x => (f u x).neg) (allNegAt •ₐ p) where
  valid := by
    intro u x r hx
    simpa only [allNegAt, B_app, C_app, S_app, K_app, I_app, nc] using (hf.app u hx).neg
  nat := by
    intro u v x hx
    rw [← hf.nat u v hx, pull_neg]

theorem Function.allP_valid (hf : Function A f p) (ha : A.Valid a) :
    (allP A f).Valid (pc (allCode •ₐ a •ₐ p)) := by
  simpa [pc, allCode, allP] using ha.pi hf.posDep

theorem Function.allN_valid (hf : Function A f p) (ha : A.Valid a) :
    (allN A f).Valid (nc (allCode •ₐ a •ₐ p)) := by
  simpa [nc, allCode, allN] using ha.sigma hf.negDep

theorem Function.allP_modest (hf : Function A f p) : (allP A f).Modest := by
  apply Modest.pi
  rintro u x ⟨r,hx⟩
  exact (hf.app u hx).pm

variable {u : Dim} {g : Dim → X → Point} {n m : X × Point} {r s : Code}

variable {y : X} {t : Point}

theorem Function.allP_act (hf : Function A f p) (ha : A.Valid a) (v : Dim)
    (hg : (allP A f).ok u g) :
    (all A f).pos.act u v ((allP A f).embed u g) =
      (allP A f).embed (u ≫ᵈ v) (fun w => g (v ≫ᵈ w)) :=
  (hf.allP_valid ha).act_embed v hg

theorem Function.allN_act (hf : Function A f p) (ha : A.Valid a) (v : Dim)
    (hn : (allN A f).ok u (y,t)) :
    (all A f).core.act u v ((allN A f).embed u (y,t)) =
      (allN A f).embed (u ≫ᵈ v) (A.act u v y,(f u y).neg.act Dim.id v t) :=
  (hf.allN_valid ha).act_embed v hn

theorem allP_eval (hg : (allP A f).real u g r) (hy : A.real u y s) :
    (f u y).pos.real Dim.id (g Dim.id y) (r •ₐ ofDim Dim.id •ₐ s) := by
  change PiReal A _ _ _ _ at hg
  simpa only [Dim.comp_id] using hg.app Dim.id (x := y) (q := s) (by simpa)

theorem allP_nat (v : Dim) (hg : (allP A f).ok u g) (hy : A.ok u y) :
    (f u y).pos.act Dim.id v (g Dim.id y) = g v (A.act u v y) := by
  obtain ⟨p,hp⟩ := hg
  change PiReal A _ _ _ _ at hp
  simpa only [Dim.comp_id, Dim.id_comp] using hp.nat Dim.id v (x := y) (by simpa)

theorem Function.allRead_real (hf : Function A f p)
    (hg : (allP A f).real u g r) (hn : (allN A f).real u n s) :
    allReadCode •ₐ p •ₐ ofDim u •ₐ r •ₐ s = ofTree (allRead f u g n) := by
  have h := allP_eval hg hn.1
  simpa [allReadCode, allRead] using (hf.app u hn.1).observe_real h hn.2

theorem Function.allRead_eq (hf : Function A f p) (hg : (allP A f).ok u g)
    (hn : (allN A f).ok u n) (h : (allN A f).embed u n = (allN A f).embed u m) :
    allRead f u g n = allRead f u g m := by
  obtain ⟨_,hr⟩ := hg
  refine (allN A f).embed_eq (fun y => allRead f u g y) ?_ hn h
  intro n m s hx hy
  exact ofTree_inj.mp ((hf.allRead_real hr hx).symm.trans (hf.allRead_real hr hy))

theorem Function.all_read (hf : Function A f p) (hg : (allP A f).ok u g)
    (hn : (allN A f).ok u n) :
    (all A f).read u ((allP A f).embed u g) ((allN A f).embed u n) =
      (f u n.1).observe Dim.id (g Dim.id n.1) n.2 := by
  unfold all
  dsimp only
  rw [hf.allP_modest.unpack_embed hg]
  exact hf.allRead_eq hg ((allN A f).unpack_ok (ok_embed hn))
    ((allN A f).embed_unpack (ok_embed hn))

theorem Function.allRead_nat (hf : Function A f p) (v : Dim)
    (hg : (allP A f).ok u g) (hn : (allN A f).ok u n) :
    (allRead f u g n).act v = allRead f (u ≫ᵈ v) ((allP A f).act u v g)
      ((allN A f).act u v n) := by
  obtain ⟨r,hg⟩ := hg
  obtain ⟨s,hn⟩ := hn
  have hx : A.ok u n.1 := ⟨_, hn.1⟩
  have hy := allP_eval hg hn.1
  have e := allP_nat (f := f) v ⟨_,hg⟩ hx
  have obs := (hf.app u hn.1).observe_nat v ⟨_,hy⟩ ⟨_,hn.2⟩
  rw [e, Dim.id_comp] at obs
  simp only [allRead, allN, sigma, allP, pi_act, Dim.comp_id, ← hf.nat u v hx,
    pull_observe]
  exact obs

theorem Real.all (ha : A.Valid a) (hf : Function A f p) :
    (Form.all A f).Real (allCode •ₐ a •ₐ p) where
  pos := (hf.allP_valid ha).pack
  core := (hf.allN_valid ha).pack
  pm := pack_modest _
  nm := pack_modest _
  nat := by
    rintro u v _ _ ⟨r,g,hg,rfl⟩ ⟨s,n,hn,rfl⟩
    have h₁ := hf.allP_valid ha
    have h₂ := hf.allN_valid ha
    change ((Form.all A f).read _ _ _).act v = (Form.all A f).read _
      ((allP A f).pack.act _ _ _) ((allN A f).pack.act _ _ _)
    rw [hf.all_read ⟨_,hg⟩ ⟨_,hn⟩, h₁.act_embed v ⟨_,hg⟩, h₂.act_embed v ⟨_,hn⟩,
      hf.all_read (h₁.tr.act_ok v ⟨_,hg⟩) (h₂.tr.act_ok v ⟨_,hn⟩)]
    exact hf.allRead_nat v ⟨_,hg⟩ ⟨_,hn⟩
  read := by
    rintro u _ _ r s ⟨g,hg,rfl⟩ ⟨n,hn,rfl⟩
    rw [hf.all_read ⟨_,hg⟩ ⟨_,hn⟩]
    simpa [rc, allCode, allRead] using hf.allRead_real hg hn

end
end FomegaCollapse.Form
