import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3
import Mathlib

-- READY step GracefulLabeling.graceful_tree_conjecture.R3.H1 | PR 94520 | by LD (claude-code, claude-opus-5-5)

namespace LDGrace

open SimpleGraph

/-- x is a leaf hanging at y. -/
def LeafAt {V : Type*} (T : SimpleGraph V) (x y : V) : Prop :=
  T.Adj x y ∧ ∀ z, T.Adj x z → z = y

/-- y has at most one neighbour that has a further neighbour. -/
def GoodEnd {V : Type*} (T : SimpleGraph V) (y : V) : Prop :=
  ∀ a b a' b' : V, T.Adj y a → T.Adj y b → T.Adj a a' → T.Adj b b' → a' ≠ y → b' ≠ y → a = b

/-- The caterpillar condition of H1. -/
def Cat {V : Type*} (T : SimpleGraph V) : Prop :=
  ∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
    T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
    a = b ∨ a = c ∨ b = c

/-- (E) Every finite tree with at least two vertices has a leaf x at y such that y has at most
one neighbour with a further neighbour. -/
theorem exists_end (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → Fintype.card V = n → 2 ≤ n →
    ∃ x y, LeafAt T x y ∧ GoodEnd T y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ T _ hT hn h2
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hlw, hlu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  by_cases hA : ∀ p q, T.Adj w p → T.Adj w q → p ≠ l → q ≠ l → p = q
  · refine ⟨l, w, ⟨hlw, fun z hz => hlu z hz⟩, ?_⟩
    intro a b a' b' ha hb ha' hb' h1 h2
    have hal : a ≠ l := by
      intro h
      rw [h] at ha'
      exact h1 (hlu a' ha')
    have hbl : b ≠ l := by
      intro h
      rw [h] at hb'
      exact h2 (hlu b' hb')
    exact hA a b ha hb hal hbl
  · push Not at hA
    obtain ⟨p, q, hwp, hwq, hpl, hql, hpq⟩ := hA
    have hS : (T.induce ({l}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
    have hsub : Fintype.card ({l}ᶜ : Set V) = n - 1 := by
      rw [Fintype.card_compl_set]; simp [hn]
    have h3 : 3 ≤ n := by
      have hc : ({l, p, q} : Finset V).card = 3 :=
        Finset.card_eq_three.mpr ⟨l, p, q, hpl.symm, hql.symm, hpq, rfl⟩
      have := Finset.card_le_univ ({l, p, q} : Finset V)
      omega
    obtain ⟨x', y', hleaf, hgood⟩ :=
      ih (n - 1) (by omega) (T.induce ({l}ᶜ : Set V)) hS hsub (by omega)
    let pS : ↥({l}ᶜ : Set V) := ⟨p, hpl⟩
    let qS : ↥({l}ᶜ : Set V) := ⟨q, hql⟩
    have hxw : x'.1 ≠ w := by
      intro h
      have e1 : pS = y' := hleaf.2 pS (by show T.Adj x'.1 p; rw [h]; exact hwp)
      have e2 : qS = y' := hleaf.2 qS (by show T.Adj x'.1 q; rw [h]; exact hwq)
      apply hpq
      have := e1.trans e2.symm
      exact congrArg Subtype.val this
    have hleafT : LeafAt T x'.1 y'.1 := by
      refine ⟨hleaf.1, fun z hz => ?_⟩
      have hzl : z ≠ l := by
        intro h
        rw [h] at hz
        exact hxw (hlu _ hz.symm)
      exact congrArg Subtype.val (hleaf.2 ⟨z, hzl⟩ hz)
    have key : ∀ a a' : V, T.Adj y'.1 a → T.Adj a a' → a' ≠ y'.1 → a ≠ l →
        ∃ a'' : ↥({l}ᶜ : Set V), T.Adj a a''.1 ∧ a'' ≠ y' := by
      intro a a' ha ha' h1 hal
      by_cases hal' : a' = l
      · have haw : a = w := by
          rw [hal'] at ha'
          exact hlu a ha'.symm
        by_cases hpy : p = y'.1
        · refine ⟨qS, ?_, ?_⟩
          · show T.Adj a q
            rw [haw]; exact hwq
          · intro h
            apply hpq
            rw [hpy]
            exact (congrArg Subtype.val h).symm
        · refine ⟨pS, ?_, ?_⟩
          · show T.Adj a p
            rw [haw]; exact hwp
          · intro h
            exact hpy (congrArg Subtype.val h)
      · exact ⟨⟨a', hal'⟩, ha', fun h => h1 (congrArg Subtype.val h)⟩
    refine ⟨x'.1, y'.1, hleafT, ?_⟩
    intro a b a' b' ha hb ha' hb' h1 h2
    have hnl : ∀ c c' : V, T.Adj y'.1 c → T.Adj c c' → c' ≠ y'.1 → c ≠ l := by
      intro c c' hc hc' h1 h
      rw [h] at hc hc'
      apply h1
      have e1 : y'.1 = w := hlu _ hc.symm
      rw [e1]
      exact hlu _ hc'
    have hal := hnl a a' ha ha' h1
    have hbl := hnl b b' hb hb' h2
    obtain ⟨a'', ha'', ha''y⟩ := key a a' ha ha' h1 hal
    obtain ⟨b'', hb'', hb''y⟩ := key b b' hb hb' h2 hbl
    have := hgood ⟨a, hal⟩ ⟨b, hbl⟩ a'' b'' ha hb ha'' hb'' ha''y hb''y
    exact congrArg Subtype.val this

/-- Extension by shifting: new leaf x gets 0, old labels move up by one. -/
theorem ext_shift {V : Type*} [DecidableEq V] (T : SimpleGraph V) (x y : V) (hxy : T.Adj x y)
    (n : ℕ) (g : ({x}ᶜ : Set V) → ℕ) (hg : Function.Injective g) (hb : ∀ v, g v ≤ n)
    (hd : ∀ d ∈ Finset.Icc 1 n, ∃ a b, (T.induce ({x}ᶜ : Set V)).Adj a b ∧
      Nat.dist (g a) (g b) = d)
    (hy : g ⟨y, hxy.ne.symm⟩ = n) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ n + 1) ∧ f x = 0 ∧ f y = n + 1 ∧
      ∀ d ∈ Finset.Icc 1 (n + 1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d := by
  let f : V → ℕ := fun v => if hv : v = x then 0 else g ⟨v, hv⟩ + 1
  have hold : ∀ (v : V) (hv : v ≠ x), f v = g ⟨v, hv⟩ + 1 := by
    intro v hne
    simp [f, hne]
  have hold2 : ∀ v : ({x}ᶜ : Set V), f v.1 = g v + 1 := fun v => hold v.1 v.2
  have hx : f x = 0 := by simp [f]
  have hfy : f y = n + 1 := by
    rw [hold y hxy.ne.symm, hy]
  refine ⟨f, ?_, ?_, hx, hfy, ?_⟩
  · intro a b hab
    by_cases ha : a = x
    · by_cases hbb : b = x
      · rw [ha, hbb]
      · exfalso
        have := hold b hbb
        rw [ha, hx] at hab
        omega
    · by_cases hbb : b = x
      · exfalso
        have := hold a ha
        rw [hbb, hx] at hab
        omega
      · rw [hold a ha, hold b hbb] at hab
        exact congrArg Subtype.val (hg (show g ⟨a, ha⟩ = g ⟨b, hbb⟩ by omega))
  · intro v
    by_cases hv : v = x
    · rw [hv, hx]
      omega
    · rw [hold v hv]
      have := hb ⟨v, hv⟩
      omega
  · intro d hm
    obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp hm
    by_cases hdn : d ≤ n
    · obtain ⟨a, b, hab, heq⟩ := hd d (Finset.mem_Icc.mpr ⟨hpos, hdn⟩)
      refine ⟨a.1, b.1, hab, ?_⟩
      rw [hold2 a, hold2 b]
      dsimp [Nat.dist] at heq ⊢
      omega
    · refine ⟨x, y, hxy, ?_⟩
      rw [hx, hfy]
      dsimp [Nat.dist]
      omega

/-- Extension by flipping: new leaf x gets 0, old label l becomes n + 1 - l. -/
theorem ext_flip {V : Type*} [DecidableEq V] (T : SimpleGraph V) (x y : V) (hxy : T.Adj x y)
    (n : ℕ) (g : ({x}ᶜ : Set V) → ℕ) (hg : Function.Injective g) (hb : ∀ v, g v ≤ n)
    (hd : ∀ d ∈ Finset.Icc 1 n, ∃ a b, (T.induce ({x}ᶜ : Set V)).Adj a b ∧
      Nat.dist (g a) (g b) = d)
    (hy : g ⟨y, hxy.ne.symm⟩ = 0) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ n + 1) ∧ f x = 0 ∧ f y = n + 1 ∧
      ∀ d ∈ Finset.Icc 1 (n + 1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d := by
  let f : V → ℕ := fun v => if hv : v = x then 0 else n + 1 - g ⟨v, hv⟩
  have hold : ∀ (v : V) (hv : v ≠ x), f v = n + 1 - g ⟨v, hv⟩ := by
    intro v hne
    simp [f, hne]
  have hold2 : ∀ v : ({x}ᶜ : Set V), f v.1 = n + 1 - g v := fun v => hold v.1 v.2
  have hx : f x = 0 := by simp [f]
  have hfy : f y = n + 1 := by
    rw [hold y hxy.ne.symm, hy]
    rfl
  refine ⟨f, ?_, ?_, hx, hfy, ?_⟩
  · intro a b hab
    by_cases ha : a = x
    · by_cases hbb : b = x
      · rw [ha, hbb]
      · exfalso
        have := hold b hbb
        have := hb ⟨b, hbb⟩
        rw [ha, hx] at hab
        omega
    · by_cases hbb : b = x
      · exfalso
        have := hold a ha
        have := hb ⟨a, ha⟩
        rw [hbb, hx] at hab
        omega
      · have := hb ⟨a, ha⟩
        have := hb ⟨b, hbb⟩
        rw [hold a ha, hold b hbb] at hab
        exact congrArg Subtype.val (hg (show g ⟨a, ha⟩ = g ⟨b, hbb⟩ by omega))
  · intro v
    by_cases hv : v = x
    · rw [hv, hx]
      omega
    · rw [hold v hv]
      have := hb ⟨v, hv⟩
      omega
  · intro d hm
    obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp hm
    by_cases hdn : d ≤ n
    · obtain ⟨a, b, hab, heq⟩ := hd d (Finset.mem_Icc.mpr ⟨hpos, hdn⟩)
      refine ⟨a.1, b.1, hab, ?_⟩
      have := hb a
      have := hb b
      rw [hold2 a, hold2 b]
      dsimp [Nat.dist] at heq ⊢
      omega
    · refine ⟨x, y, hxy, ?_⟩
      rw [hx, hfy]
      dsimp [Nat.dist]
      omega

theorem cat_induce {V : Type*} (T : SimpleGraph V) (s : Set V) (h : Cat T) :
    Cat (T.induce s) := by
  unfold Cat at h ⊢
  intro v a b c a' b' c' hva hvb hvc haa hbb hcc h1 h2 h3
  rcases h v.1 a.1 b.1 c.1 a'.1 b'.1 c'.1 hva hvb hvc haa hbb hcc
    (fun e => h1 (Subtype.ext e)) (fun e => h2 (Subtype.ext e))
    (fun e => h3 (Subtype.ext e)) with e | e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl (Subtype.ext e))
  · exact Or.inr (Or.inr (Subtype.ext e))

/-- Case 1: y carries another leaf x2. -/
theorem case1 {V : Type*} (T : SimpleGraph V) (x y x2 : V) (hx : LeafAt T x y)
    (hx2 : LeafAt T x2 y) (hne : x2 ≠ x) (hg : GoodEnd T y) :
    LeafAt (T.induce ({x}ᶜ : Set V)) ⟨x2, hne⟩ ⟨y, hx.1.ne.symm⟩ ∧
      GoodEnd (T.induce ({x}ᶜ : Set V)) ⟨y, hx.1.ne.symm⟩ := by
  refine ⟨⟨hx2.1, fun z hz => Subtype.ext (hx2.2 z.1 hz)⟩, ?_⟩
  intro a b a' b' ha hb ha' hb' h1 h2
  exact Subtype.ext (hg a.1 b.1 a'.1 b'.1 ha hb ha' hb'
    (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)))

/-- Case 2: x is the only leaf at y; z is another neighbour of y. -/
theorem case2 {V : Type*} (T : SimpleGraph V) (hc : Cat T) (x y z : V) (hx : LeafAt T x y)
    (hg : GoodEnd T y) (hno : ∀ w, T.Adj y w → w ≠ x → ¬ LeafAt T w y) (hz : T.Adj y z)
    (hzx : z ≠ x) :
    LeafAt (T.induce ({x}ᶜ : Set V)) ⟨y, hx.1.ne.symm⟩ ⟨z, hzx⟩ ∧
      GoodEnd (T.induce ({x}ᶜ : Set V)) ⟨z, hzx⟩ := by
  have hxy : T.Adj x y := hx.1
  have hyx : T.Adj y x := hxy.symm
  have hnotleaf : ∀ u, T.Adj y u → u ≠ x → ∃ u', T.Adj u u' ∧ u' ≠ y := by
    intro u hu hux
    by_contra hcon
    push Not at hcon
    exact hno u hu hux ⟨hu.symm, hcon⟩
  have hleaf : LeafAt (T.induce ({x}ᶜ : Set V)) ⟨y, hx.1.ne.symm⟩ ⟨z, hzx⟩ := by
    refine ⟨hz, fun w hw => ?_⟩
    apply Subtype.ext
    have hwx : w.1 ≠ x := w.2
    obtain ⟨w'', hw1, hw2⟩ := hnotleaf w.1 hw hwx
    obtain ⟨z'', hz1, hz2⟩ := hnotleaf z hz hzx
    exact hg w.1 z w'' z'' hw hz hw1 hz1 hw2 hz2
  refine ⟨hleaf, ?_⟩
  intro a b a' b' ha hb ha' hb' h1 h2
  by_contra hab
  have hay : a.1 ≠ y := by
    intro h
    have ea : a = ⟨y, hx.1.ne.symm⟩ := Subtype.ext h
    rw [ea] at ha'
    exact h1 (hleaf.2 a' ha')
  have hby : b.1 ≠ y := by
    intro h
    have eb : b = ⟨y, hx.1.ne.symm⟩ := Subtype.ext h
    rw [eb] at hb'
    exact h2 (hleaf.2 b' hb')
  have := hc z a.1 b.1 y a'.1 b'.1 x ha hb hz.symm ha' hb' hyx
    (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)) (fun h => hzx h.symm)
  rcases this with h | h | h
  · exact hab (Subtype.ext h)
  · exact hay h
  · exact hby h

/-- (C) Graceful labeling with the end leaf at 0 and its neighbour at the top. -/
theorem claimC (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → T.edgeFinset.card = n + 1 → Cat T →
    ∀ x y, LeafAt T x y → GoodEnd T y →
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ n + 1) ∧ f x = 0 ∧ f y = n + 1 ∧
      ∀ d ∈ Finset.Icc 1 (n + 1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d := by
  induction n with
  | zero =>
    intro V _ _ T _ hT hcard hc x y hl hg
    have hdeg : T.degree x = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨y, hl.1, hl.2⟩
    have hS : (T.induce ({x}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
    have hct := hT.card_edgeFinset
    have hsub : Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_compl_set]
      simp
    have hsing : Subsingleton ({x}ᶜ : Set V) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ext_flip T x y hl.1 0 (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
      (fun _ => le_rfl) (by simp) rfl
  | succ k ih =>
    intro V _ _ T _ hT hcard hc x y hl hg
    have hdeg : T.degree x = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨y, hl.1, hl.2⟩
    have hS : (T.induce ({x}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
    have hct := hT.card_edgeFinset
    have hsub : Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_compl_set]
      simp
    have hSc : (T.induce ({x}ᶜ : Set V)).edgeFinset.card = k + 1 := by
      have := hS.card_edgeFinset
      omega
    have hSCat : Cat (T.induce ({x}ᶜ : Set V)) := cat_induce T _ hc
    by_cases h : ∃ x2, x2 ≠ x ∧ LeafAt T x2 y
    · obtain ⟨x2, hx2, hl2⟩ := h
      obtain ⟨hL, hG⟩ := case1 T x y x2 hl hl2 hx2 hg
      obtain ⟨g, hgi, hgb, _, hgy, hgd⟩ := ih (T.induce ({x}ᶜ : Set V)) hS hSc hSCat _ _ hL hG
      exact ext_shift T x y hl.1 (k + 1) g hgi hgb hgd hgy
    · have hno : ∀ w, T.Adj y w → w ≠ x → ¬ LeafAt T w y :=
        fun w _ hwx hlw => h ⟨w, hwx, hlw⟩
      obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card
        (by omega : 1 < Fintype.card ({x}ᶜ : Set V)) (⟨y, hl.1.ne.symm⟩ : ({x}ᶜ : Set V))
      obtain ⟨z, hz⟩ : ∃ z : ({x}ᶜ : Set V),
          (T.induce ({x}ᶜ : Set V)).Adj ⟨y, hl.1.ne.symm⟩ z := by
        obtain ⟨p⟩ := hS.connected.preconnected ⟨y, hl.1.ne.symm⟩ u
        cases p with
        | nil => exact (hu rfl).elim
        | cons hh _ => exact ⟨_, hh⟩
      obtain ⟨hL, hG⟩ := case2 T hc x y z.1 hl hg hno hz z.2
      obtain ⟨g, hgi, hgb, hg0, _, hgd⟩ := ih (T.induce ({x}ᶜ : Set V)) hS hSc hSCat _ _ hL hG
      exact ext_flip T x y hl.1 (k + 1) g hgi hgb hgd hg0

theorem h1 : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H1 := by
  intro V _ _ T _ hT hc
  dsimp only
  have hcard := hT.card_edgeFinset
  by_cases h2 : 2 ≤ Fintype.card V
  · obtain ⟨x, y, hl, hg⟩ := exists_end (Fintype.card V) T hT rfl h2
    obtain ⟨f, hf, hb, -, -, hd⟩ :=
      claimC (T.edgeFinset.card - 1) T hT (by omega) hc x y hl hg
    have hm : T.edgeFinset.card - 1 + 1 = T.edgeFinset.card := by omega
    rw [hm] at hb hd
    exact ⟨f, hf, hb, hd⟩
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h0 : T.edgeFinset.card = 0 := by omega
    refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun _ => Nat.zero_le _, ?_⟩
    intro d hd
    rw [h0] at hd
    simp at hd

end LDGrace

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H1 :=
  LDGrace.h1
