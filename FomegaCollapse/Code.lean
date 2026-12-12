import FomegaCollapse.Tree

namespace FomegaCollapse

inductive Data where
  | dim (u : Dim)
  | tree (t : Tree)
  | nat (n : Nat)
  | bit (b : Bool)

/-- A graph model with disjoint injections for data and pairs. -/
inductive Token where
  | atom (d : Data)
  | edge (input : List Token) (output : Token)
  | left (t : Token)
  | right (t : Token)

def Code : Type := Token → Prop

namespace Code

private def reads (x : Code) (s : List Token) : Prop :=
  ∀ t ∈ s, x t

def app (f x : Code) : Code := fun t =>
  ∃ s, reads x s ∧ f (.edge s t)

infixl:90 " •ₐ " => FomegaCollapse.Code.app

private def tab (s : List Token) : Code := fun t => t ∈ s

private theorem single (t : Token) {x : Code} (h : x t) : reads x [t] := by
  intro a ha
  simp only [List.mem_singleton] at ha
  exact ha ▸ h

private theorem noReads (x : Code) : reads x [] := by
  intro a ha
  cases ha

def K : Code
  | .edge s (.edge _ a) => a ∈ s
  | _ => False

@[simp] theorem K_app (x y : Code) : K •ₐ x •ₐ y = x := by
  funext t
  apply propext
  constructor
  · rintro ⟨_, _, s, hs, ht⟩
    exact hs _ ht
  · intro ht
    exact ⟨[], noReads _, [t], single _ ht, List.mem_singleton_self _⟩

private def below (x y : Code) := ∀ t, x t → y t

private theorem app_mono {x x' y y' : Code}
    (hx : below x x') (hy : below y y') : below (x •ₐ y) (x' •ₐ y') := by
  rintro a ⟨s, hs, h⟩
  exact ⟨s, fun t ht => hy _ (hs t ht), hx _ h⟩

private theorem appendReads {x : Code} {a b : List Token}
    (ha : reads x a) (hb : reads x b) : reads x (a ++ b) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha _) (hb _)

/-- Finitely many output tokens use only finitely many tokens of both inputs. -/
private theorem finite {y z : Code} {s : List Token} (h : reads (y •ₐ z) s) :
    ∃ b c, reads y b ∧ reads z c ∧ reads (tab b •ₐ tab c) s := by
  induction s with
  | nil => exact ⟨[], [], noReads _, noReads _, noReads _⟩
  | cons t s ih =>
    obtain ⟨l, hl, he⟩ := h t (List.mem_cons_self ..)
    obtain ⟨b, c, hb, hc, hr⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨.edge l t :: b, l ++ c, ?_, appendReads hl hc, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact hb _ hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨l, fun _ ha => List.mem_append_left _ ha, List.mem_cons_self ..⟩
      · exact app_mono (fun _ ha => List.mem_cons_of_mem _ ha)
          (fun _ ha => List.mem_append_right _ ha) _ (hr _ hx)

def S : Code
  | .edge a (.edge b (.edge c t)) =>
    (tab a •ₐ tab c •ₐ (tab b •ₐ tab c)) t
  | _ => False

@[simp] theorem S_app (x y z : Code) :
    S •ₐ x •ₐ y •ₐ z = x •ₐ z •ₐ (y •ₐ z) := by
  funext t
  apply propext
  constructor
  · rintro ⟨c, hc, b, hb, a, ha, h⟩
    exact app_mono (app_mono (x := tab a) (y := tab c) ha hc)
      (app_mono (x := tab b) (y := tab c) hb hc) t h
  · rintro ⟨s, hs, u, hu, he⟩
    obtain ⟨b, c, hb, hc, hr⟩ := finite hs
    refine ⟨u ++ c, appendReads hu hc, b, hb, [.edge u (.edge s t)], single _ he, ?_⟩
    change (tab _ •ₐ tab _ •ₐ (tab _ •ₐ tab _)) t
    exact ⟨s, fun _ ht => app_mono (x := tab b) (y := tab c)
      (fun _ ha => ha) (fun _ ha => List.mem_append_right _ ha) _ (hr _ ht),
      u, fun _ h => List.mem_append_left _ h, List.mem_singleton_self _⟩

def pair (x y : Code) : Code
  | .left t => x t
  | .right t => y t
  | _ => False

def mk : Code
  | .edge a (.edge _ (.left t)) => t ∈ a
  | .edge _ (.edge b (.right t)) => t ∈ b
  | _ => False

@[simp] theorem mk_app (x y : Code) : mk •ₐ x •ₐ y = pair x y := by
  funext t
  apply propext
  constructor
  · rintro ⟨b, hb, a, ha, ht⟩
    cases t with
    | left t => exact ha _ ht
    | right t => exact hb _ ht
    | _ => exact ht
  · intro ht
    cases t with
    | left t => exact ⟨[], noReads _, [t], single _ ht, List.mem_singleton_self _⟩
    | right t => exact ⟨[t], single _ ht, [], noReads _, List.mem_singleton_self _⟩
    | _ => exact False.elim ht

def fst : Code
  | .edge s t => Token.left t ∈ s
  | _ => False

def snd : Code
  | .edge s t => Token.right t ∈ s
  | _ => False

@[simp] theorem fst_pair (x y : Code) : fst •ₐ pair x y = x := by
  funext t
  apply propext
  constructor
  · rintro ⟨s, hs, ht⟩
    exact hs (.left t) ht
  · intro ht
    exact ⟨[.left t], single _ ht, List.mem_singleton_self _⟩

@[simp] theorem snd_pair (x y : Code) : snd •ₐ pair x y = y := by
  funext t
  apply propext
  constructor
  · rintro ⟨s, hs, ht⟩
    exact hs (.right t) ht
  · intro ht
    exact ⟨[.right t], single _ ht, List.mem_singleton_self _⟩

def data (d : Data) : Code := fun t => t = .atom d

theorem data_injective : Function.Injective data := by
  intro a b e
  have eq : data b (.atom a) := e ▸ (show data a (.atom a) from rfl)
  exact Token.atom.inj eq

@[simp] theorem data_inj {a b : Data} : data a = data b ↔ a = b :=
  ⟨fun h => data_injective h, congrArg data⟩

def un (f : Data → Code) : Code
  | .edge [.atom d] t => f d t
  | _ => False

@[simp] theorem un_data (f : Data → Code) (d : Data) : un f •ₐ data d = f d := by
  funext t
  apply propext
  constructor
  · rintro ⟨s, hs, ht⟩
    cases s with
    | nil => exact False.elim ht
    | cons a s =>
      have ha : a = .atom d := hs _ (List.mem_cons_self ..)
      subst a
      cases s with
      | nil => exact ht
      | cons => exact False.elim ht
  · intro ht
    exact ⟨[.atom d], single _ rfl, ht⟩

end Code
end FomegaCollapse
