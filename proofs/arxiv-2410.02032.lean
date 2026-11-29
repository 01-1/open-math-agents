import OMAStatements.S_arxiv_2410_02032

-- Problem: On the Factor Complexity Associated with a Family of Multidimensional Continued Fraction Algorithms
-- Upstream: formal-conjectures statements/arxiv-2410.02032.lean:0 (declaration OMA.S_arxiv_2410_02032.main)
-- Credit: @rodolfoquint

namespace Arxiv241002032Proof

open OMA.S_arxiv_2410_02032

abbrev subst0 (w : Word) : Word := subst false w
abbrev subst1 (w : Word) : Word := subst true w

lemma subst0_nil : subst0 [] = [] := rfl
lemma subst1_nil : subst1 [] = [] := rfl

lemma subst0_cons (c : Letter) (w : Word) : subst0 (c :: w) = S0 c ++ subst0 w := rfl
lemma subst1_cons (c : Letter) (w : Word) : subst1 (c :: w) = S1 c ++ subst1 w := rfl

lemma subst0_append (u v : Word) : subst0 (u ++ v) = subst0 u ++ subst0 v := by
  simp [subst0, subst, List.flatMap_append]

lemma subst1_append (u v : Word) : subst1 (u ++ v) = subst1 u ++ subst1 v := by
  simp [subst1, subst, List.flatMap_append]

lemma S0_val0 : S0 0 = [1] := rfl
lemma S0_val1 : S0 1 = [0, 2] := rfl
lemma S0_val2 : S0 2 = [2] := rfl

lemma S1_val0 : S1 0 = [0] := rfl
lemma S1_val1 : S1 1 = [1] := rfl
lemma S1_val2 : S1 2 = [0, 2] := rfl

lemma fin3_cases (c : Letter) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

lemma sum_fin3 {M : Type*} [AddCommMonoid M] (f : Letter → M) :
    ∑ c : Letter, f c = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

lemma card_filter_fin3 (P : Letter → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-! ### Parikh vectors and lower sets -/

def cnt (c : Letter) (w : Word) : ℕ := w.count c

def parikh (w : Word) : ℕ × ℕ × ℕ := (cnt 0 w, cnt 1 w, cnt 2 w)

def pLe (p q : ℕ × ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2

def IsLower (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p q, pLe p q → q ∈ D → p ∈ D

def M0 (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.1, p.1, p.2.1 + p.2.2)
def M1 (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1 + p.2.2, p.2.1, p.2.2)

lemma cnt_nil (c : Letter) : cnt c [] = 0 := rfl

lemma cnt_cons (c a : Letter) (w : Word) :
    cnt c (a :: w) = cnt c w + if a = c then 1 else 0 := by
  simp only [cnt, List.count_cons, beq_iff_eq]

lemma cnt_append (c : Letter) (u v : Word) : cnt c (u ++ v) = cnt c u + cnt c v := by
  simp [cnt, List.count_append]

lemma cnt_sum_eq_length (w : Word) : cnt 0 w + cnt 1 w + cnt 2 w = w.length := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rcases fin3_cases a with rfl | rfl | rfl <;> (simp [cnt_cons]; omega)

lemma parikh_subst0 (u : Word) : parikh (subst0 u) = M0 (parikh u) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [parikh, M0, Prod.mk.injEq] at ih ⊢
    rcases ih with ⟨h0, h1, h2⟩
    rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [subst0_cons, S0_val0, S0_val1, S0_val2, cnt_cons, h0, h1, h2] <;> omega

lemma parikh_subst1 (u : Word) : parikh (subst1 u) = M1 (parikh u) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [parikh, M1, Prod.mk.injEq] at ih ⊢
    rcases ih with ⟨h0, h1, h2⟩
    rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [subst1_cons, S1_val0, S1_val1, S1_val2, cnt_cons, h0, h1, h2] <;> omega

lemma M0_mono {p q : ℕ × ℕ × ℕ} (h : pLe p q) : pLe (M0 p) (M0 q) := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨h2, h1, Nat.add_le_add h2 h3⟩

lemma M1_mono {p q : ℕ × ℕ × ℕ} (h : pLe p q) : pLe (M1 p) (M1 q) := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨Nat.add_le_add h1 h3, h2, h3⟩

/-! ### Finite word enumeration by length and Parikh vector -/

def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (Finset.univ : Finset Letter).biUnion fun c => (wordsOfLen n).image (c :: ·)

lemma mem_wordsOfLen {n : ℕ} {w : Word} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c, u, hu, rfl⟩
      simp [ih.mp hu]
    · intro h
      cases w with
      | nil => simp at h
      | cons c u =>
        exact ⟨c, u, ih.mpr (by simpa using h), rfl⟩

def wordsOfParikh (p : ℕ × ℕ × ℕ) : Finset Word :=
  (wordsOfLen (p.1 + p.2.1 + p.2.2)).filter fun w => parikh w = p

lemma mem_wordsOfParikh {p : ℕ × ℕ × ℕ} {w : Word} :
    w ∈ wordsOfParikh p ↔ parikh w = p := by
  simp only [wordsOfParikh, Finset.mem_filter, mem_wordsOfLen]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hsum := cnt_sum_eq_length w
    have h1 : cnt 0 w = p.1 := congrArg Prod.fst h
    have h2 : cnt 1 w = p.2.1 := congrArg (fun x => x.2.1) h
    have h3 : cnt 2 w = p.2.2 := congrArg (fun x => x.2.2) h
    omega

def wordsIn (D : Finset (ℕ × ℕ × ℕ)) : Finset Word :=
  D.biUnion wordsOfParikh

lemma mem_wordsIn {D : Finset (ℕ × ℕ × ℕ)} {w : Word} :
    w ∈ wordsIn D ↔ parikh w ∈ D := by
  simp [wordsIn, mem_wordsOfParikh]

/-! ### Language images and basic properties -/

def img0 (L : Word → Prop) (v : Word) : Prop := ∃ u, L u ∧ v <:+: subst0 u
def img1 (L : Word → Prop) (v : Word) : Prop := ∃ u, L u ∧ v <:+: subst1 u

structure Basic (L : Word → Prop) : Prop where
  fact : ∀ {u v : Word}, L v → u <:+: v → L u
  left_ext : ∀ {w : Word}, L w → ∃ a : Letter, L (a :: w)
  right_ext : ∀ {w : Word}, L w → ∃ b : Letter, L (w ++ [b])
  has0 : L [0]
  has1 : L [1]
  has2 : L [2]
  has02 : L [0, 2]

lemma Basic.has_nil {L : Word → Prop} (hL : Basic L) : L [] :=
  hL.fact hL.has0 List.nil_infix

lemma Basic.drop_left {L : Word → Prop} (hL : Basic L) {a : Letter} {w : Word}
    (h : L (a :: w)) : L w :=
  hL.fact h ⟨[a], [], by simp⟩

lemma Basic.drop_right {L : Word → Prop} (hL : Basic L) {w : Word} {b : Letter}
    (h : L (w ++ [b])) : L w :=
  hL.fact h ⟨[], [b], by simp⟩

lemma Basic.drop_both {L : Word → Prop} (hL : Basic L) {a : Letter} {w : Word} {b : Letter}
    (h : L (a :: w ++ [b])) : L w :=
  hL.drop_right (hL.drop_left h)

/-! ### Injectivity and exact desubstitution for S0 and S1 -/

lemma subst0_inj : Function.Injective subst0 := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b t =>
      rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [subst0_nil, subst0_cons, S0_val0, S0_val1, S0_val2] at hv
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      rcases fin3_cases a with rfl | rfl | rfl <;>
        simp [subst0_nil, subst0_cons, S0_val0, S0_val1, S0_val2] at hv
    | cons b t =>
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [subst0_cons, S0_val0, S0_val1, S0_val2] at hv
      · exact congrArg (0 :: ·) (ih hv)
      · exact congrArg (1 :: ·) (ih hv)
      · exact congrArg (2 :: ·) (ih hv)

lemma subst1_inj : Function.Injective subst1 := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton t b =>
      rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [subst1_nil, subst1_append, subst1_cons, S1_val0, S1_val1, S1_val2] at hv
  | append_singleton u a ih =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil =>
      rcases fin3_cases a with rfl | rfl | rfl <;>
        simp [subst1_nil, subst1_append, subst1_cons, S1_val0, S1_val1, S1_val2] at hv
    | append_singleton t b =>
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      · simp only [subst1_append, subst1_cons, S1_val0, subst1_nil, List.append_nil] at hv
        exact congrArg (· ++ [0]) (ih (List.append_inj_left' hv rfl))
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val0, S1_val1, subst1_nil] at this
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil] at this
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val1, S1_val0, subst1_nil] at this
      · simp only [subst1_append, subst1_cons, S1_val1, subst1_nil, List.append_nil] at hv
        exact congrArg (· ++ [1]) (ih (List.append_inj_left' hv rfl))
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val1, S1_val2, subst1_nil] at this
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val2, S1_val0, subst1_nil] at this
      · have := congrArg List.getLast? hv
        simp [subst1_append, subst1_cons, S1_val2, S1_val1, subst1_nil] at this
      · simp only [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_nil] at hv
        exact congrArg (· ++ [2]) (ih (List.append_inj_left' hv rfl))

lemma subst0_eq_append (w : Word) (x y : Word) (h : subst0 w = x ++ y) :
    (∃ w1 w2, w = w1 ++ w2 ∧ x = subst0 w1 ∧ y = subst0 w2) ∨
    (∃ w1 w2, w = w1 ++ [1] ++ w2 ∧ x = subst0 w1 ++ [0] ∧ y = 2 :: subst0 w2) := by
  induction w generalizing x y with
  | nil =>
    simp [subst0_nil] at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inl ⟨[], [], rfl, rfl, rfl⟩
  | cons c t ih =>
    rcases fin3_cases c with rfl | rfl | rfl
    · simp only [subst0_cons, S0_val0, List.singleton_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 0 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, ht⟩
        rcases ih x' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
        · exact Or.inl ⟨0 :: w1, w2, rfl, rfl, rfl⟩
        · exact Or.inr ⟨0 :: w1, w2, rfl, rfl, rfl⟩
    · simp only [subst0_cons, S0_val1, List.cons_append, List.nil_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 1 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, h1⟩
        cases x' with
        | nil =>
          simp at h1
          exact Or.inr ⟨[], t, rfl, rfl, h1.symm⟩
        | cons b x'' =>
          simp only [List.cons_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, ht⟩
          rcases ih x'' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
          · exact Or.inl ⟨1 :: w1, w2, rfl, rfl, rfl⟩
          · exact Or.inr ⟨1 :: w1, w2, rfl, rfl, rfl⟩
    · simp only [subst0_cons, S0_val2, List.singleton_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 2 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, ht⟩
        rcases ih x' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
        · exact Or.inl ⟨2 :: w1, w2, rfl, rfl, rfl⟩
        · exact Or.inr ⟨2 :: w1, w2, rfl, rfl, rfl⟩

lemma subst0_not_endsWith0 (u : Word) (v : Word) : subst0 u ≠ v ++ [0] := by
  intro h
  cases u using List.reverseRecOn with
  | nil => simp [subst0_nil] at h
  | append_singleton u c =>
    have := congrArg List.getLast? h
    rcases fin3_cases c with rfl | rfl | rfl <;>
      simp [subst0_nil, subst0_append, subst0_cons, S0_val0, S0_val1, S0_val2] at this

lemma subst0_infix_decomp {w v : Word} (hv : v <:+: subst0 w) :
    (∃ u, u <:+: w ∧ v = subst0 u) ∨
    (∃ u, (1 :: u) <:+: w ∧ v = 2 :: subst0 u) ∨
    (∃ u, (u ++ [1]) <:+: w ∧ v = subst0 u ++ [0]) ∨
    (∃ u, (1 :: u ++ [1]) <:+: w ∧ v = 2 :: subst0 u ++ [0]) := by
  rcases hv with ⟨p, s, hps⟩
  have h1 := subst0_eq_append w p (v ++ s) (by simpa [List.append_assoc] using hps.symm)
  rcases h1 with ⟨w1, w2, rfl, rfl, hy⟩ | ⟨w1, w2, rfl, rfl, hy⟩
  · have h2 := subst0_eq_append w2 v s hy.symm
    rcases h2 with ⟨u, w3, rfl, rfl, rfl⟩ | ⟨u, w3, rfl, rfl, rfl⟩
    · exact Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩))
  · cases v with
    | nil =>
      exact Or.inl ⟨[], List.nil_infix, rfl⟩
    | cons a v' =>
      simp only [List.cons_append, List.cons.injEq] at hy
      rcases hy with ⟨rfl, hy'⟩
      have h2 := subst0_eq_append w2 v' s hy'.symm
      rcases h2 with ⟨u, w3, rfl, rfl, rfl⟩ | ⟨u, w3, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩))

lemma subst0_eq_2_cons_iff {u u' : Word} :
    subst0 u = 2 :: subst0 u' ↔ u = 2 :: u' := by
  constructor
  · intro h
    have : subst0 u = subst0 (2 :: u') := by simpa [subst0_cons, S0_val2] using h
    exact subst0_inj this
  · rintro rfl; rfl

lemma img0_subst0_iff {L : Word → Prop} (hL : Basic L) (u : Word) :
    img0 L (subst0 u) ↔
      match u with
      | [] => True
      | 0 :: u' => L (0 :: u')
      | 1 :: u' => L (1 :: u')
      | 2 :: u' => L (1 :: u') ∨ L (2 :: u') := by
  constructor
  · rintro ⟨w, hw, hin⟩
    rcases subst0_infix_decomp hin with
      ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩
    · have rfl_u := subst0_inj heq
      subst rfl_u
      cases u with
      | nil => trivial
      | cons c u' =>
        rcases fin3_cases c with rfl | rfl | rfl
        · exact hL.fact hw hu0
        · exact hL.fact hw hu0
        · exact Or.inr (hL.fact hw hu0)
    · have hu := subst0_eq_2_cons_iff.mp heq
      subst hu
      exact Or.inl (hL.fact hw hu0)
    · exfalso; exact subst0_not_endsWith0 u (subst0 u0) heq
    · exfalso; exact subst0_not_endsWith0 u (2 :: subst0 u0) (by simpa [List.cons_append] using heq)
  · intro h
    cases u with
    | nil => exact ⟨[0], hL.has0, List.nil_infix⟩
    | cons c u' =>
      rcases fin3_cases c with rfl | rfl | rfl
      · exact ⟨0 :: u', h, List.infix_refl _⟩
      · exact ⟨1 :: u', h, List.infix_refl _⟩
      · rcases h with h1 | h2
        · refine ⟨1 :: u', h1, ⟨[0], [], ?_⟩⟩
          simp [subst0_cons, S0_val1, S0_val2]
        · exact ⟨2 :: u', h2, List.infix_refl _⟩

lemma img0_endsWith0_decomp {L : Word → Prop} {v : Word} :
    img0 L (v ++ [0]) ↔ ∃ u, v = subst0 u ∧ img0 L (subst0 (u ++ [1])) := by
  constructor
  · rintro ⟨w, hw, hin⟩
    rcases subst0_infix_decomp hin with
      ⟨u0, _, heq⟩ | ⟨u0, _, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩
    · exfalso; exact subst0_not_endsWith0 u0 v heq.symm
    · exfalso; exact subst0_not_endsWith0 (2 :: u0) v (by simpa [subst0_cons, S0_val2] using heq.symm)
    · have hv : v = subst0 u0 := List.append_inj_left' heq rfl
      refine ⟨u0, hv, w, hw, ?_⟩
      exact List.IsInfix.flatMap hu0 _
    · have hv : v = subst0 (2 :: u0) := by
        have h' : v ++ [0] = (2 :: subst0 u0) ++ [0] := by simpa [List.cons_append] using heq
        exact List.append_inj_left' h' rfl
      refine ⟨2 :: u0, hv, w, hw, ?_⟩
      have hsub : subst0 (1 :: u0 ++ [1]) <:+: subst0 w := List.IsInfix.flatMap hu0 _
      have h2 : subst0 ((2 :: u0) ++ [1]) <:+: subst0 (1 :: u0 ++ [1]) := by
        refine ⟨[0], [], ?_⟩
        simp [subst0_append, subst0_cons, S0_val1, S0_val2, subst0_nil]
      exact h2.trans hsub
  · rintro ⟨u, rfl, w, hw, hin⟩
    refine ⟨w, hw, ?_⟩
    have hpre : subst0 u ++ [0] <:+: subst0 (u ++ [1]) := by
      refine ⟨[], [2], ?_⟩
      simp [subst0_append, subst0_cons, S0_val1, subst0_nil, List.append_assoc]
    exact hpre.trans hin

lemma img0_of_not_endsWith0 {L : Word → Prop} {v : Word}
    (hv : img0 L v) (h0 : ¬ ∃ v', v = v' ++ [0]) : ∃ u, v = subst0 u := by
  rcases hv with ⟨w, _, hin⟩
  rcases subst0_infix_decomp hin with
    ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
  · exact ⟨u, rfl⟩
  · exact ⟨2 :: u, rfl⟩
  · exact absurd ⟨subst0 u, rfl⟩ h0
  · exact absurd ⟨2 :: subst0 u, by simp [List.cons_append]⟩ h0

lemma img0_endsWith0_right {L : Word → Prop} {v : Word} {b : Letter}
    (hv : img0 L (v ++ [0])) : img0 L (v ++ [0] ++ [b]) ↔ b = 2 := by
  rcases (img0_endsWith0_decomp).mp hv with ⟨u, rfl, h1⟩
  constructor
  · intro hb
    rcases fin3_cases b with rfl | rfl | rfl
    · exfalso
      rcases (img0_endsWith0_decomp).mp hb with ⟨u', hu', _⟩
      exact subst0_not_endsWith0 u' (subst0 u) hu'.symm
    · exfalso
      have hnot0 : ¬ ∃ t, subst0 u ++ [0] ++ [1] = t ++ [0] := by
        rintro ⟨t, ht⟩
        have := congrArg List.getLast? ht
        simp at this
      rcases img0_of_not_endsWith0 hb hnot0 with ⟨u', hu'⟩
      cases u' using List.reverseRecOn with
      | nil => simp [subst0_nil] at hu'
      | append_singleton u'' c =>
        rcases fin3_cases c with rfl | rfl | rfl
        · simp only [subst0_append, subst0_cons, S0_val0, subst0_nil, List.append_nil] at hu'
          have h1' : subst0 u ++ [0] = subst0 u'' := List.append_inj_left' hu' rfl
          exact subst0_not_endsWith0 u'' (subst0 u) h1'.symm
        · have := congrArg List.getLast? hu'
          simp [subst0_append, subst0_cons, S0_val1, subst0_nil] at this
        · have := congrArg List.getLast? hu'
          simp [subst0_append, subst0_cons, S0_val2, subst0_nil] at this
    · rfl
  · rintro rfl
    simpa [subst0_append, subst0_cons, S0_val1, subst0_nil, List.append_assoc] using h1

lemma img0_basic {L : Word → Prop} (hL : Basic L) : Basic (img0 L) where
  fact := fun ⟨w, hw, h1⟩ h2 => ⟨w, hw, h2.trans h1⟩
  left_ext := by
    rintro v ⟨w, hw, hin⟩
    rcases hL.left_ext hw with ⟨a, ha⟩
    rcases hin with ⟨p, s, hps⟩
    cases p with
    | nil =>
      have hne : S0 a ≠ [] := by rcases fin3_cases a with rfl | rfl | rfl <;> decide
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨c, r, hcr⟩
      have hSa : S0 a = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
      refine ⟨c, a :: w, ha, r.reverse, s, ?_⟩
      simp [subst0_cons, hSa, ← hps, List.append_assoc]
    | cons a0 p' =>
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a0 p')) with ⟨d, r', hdr⟩
      have hp : a0 :: p' = r'.reverse ++ [d] := by simpa using congrArg List.reverse hdr
      refine ⟨d, w, hw, r'.reverse, s, ?_⟩
      rw [← hps, hp]; simp [List.append_assoc]
  right_ext := by
    rintro v ⟨w, hw, hin⟩
    rcases hL.right_ext hw with ⟨b, hb⟩
    rcases hin with ⟨p, s, hps⟩
    cases s with
    | nil =>
      have hne : S0 b ≠ [] := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
      rcases List.exists_cons_of_ne_nil hne with ⟨c, s', hcs⟩
      refine ⟨c, w ++ [b], hb, p, s', ?_⟩
      simp [subst0_append, subst0_cons, subst0_nil, hcs, ← hps, List.append_assoc]
    | cons c s' =>
      exact ⟨c, w, hw, p, s', by simpa [List.append_assoc] using hps⟩
  has0 := ⟨[1], hL.has1, ⟨[], [2], rfl⟩⟩
  has1 := ⟨[0], hL.has0, ⟨[], [], rfl⟩⟩
  has2 := ⟨[2], hL.has2, ⟨[], [], rfl⟩⟩
  has02 := ⟨[1], hL.has1, ⟨[], [], rfl⟩⟩

/-! ### Exact desubstitution for S1 -/

lemma subst1_eq_append (w : Word) (x y : Word) (h : subst1 w = x ++ y) :
    (∃ w1 w2, w = w1 ++ w2 ∧ x = subst1 w1 ∧ y = subst1 w2) ∨
    (∃ w1 w2, w = w1 ++ [2] ++ w2 ∧ x = subst1 w1 ++ [0] ∧ y = 2 :: subst1 w2) := by
  induction w generalizing x y with
  | nil =>
    simp [subst1_nil] at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inl ⟨[], [], rfl, rfl, rfl⟩
  | cons c t ih =>
    rcases fin3_cases c with rfl | rfl | rfl
    · simp only [subst1_cons, S1_val0, List.singleton_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 0 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, ht⟩
        rcases ih x' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
        · exact Or.inl ⟨0 :: w1, w2, rfl, rfl, rfl⟩
        · exact Or.inr ⟨0 :: w1, w2, rfl, rfl, rfl⟩
    · simp only [subst1_cons, S1_val1, List.singleton_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 1 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, ht⟩
        rcases ih x' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
        · exact Or.inl ⟨1 :: w1, w2, rfl, rfl, rfl⟩
        · exact Or.inr ⟨1 :: w1, w2, rfl, rfl, rfl⟩
    · simp only [subst1_cons, S1_val2, List.cons_append, List.nil_append] at h
      cases x with
      | nil =>
        simp at h
        exact Or.inl ⟨[], 2 :: t, rfl, rfl, h.symm⟩
      | cons a x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, h1⟩
        cases x' with
        | nil =>
          simp at h1
          exact Or.inr ⟨[], t, rfl, rfl, h1.symm⟩
        | cons b x'' =>
          simp only [List.cons_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, ht⟩
          rcases ih x'' y ht with ⟨w1, w2, rfl, rfl, rfl⟩ | ⟨w1, w2, rfl, rfl, rfl⟩
          · exact Or.inl ⟨2 :: w1, w2, rfl, rfl, rfl⟩
          · exact Or.inr ⟨2 :: w1, w2, rfl, rfl, rfl⟩

lemma subst1_not_startsWith2 (u : Word) (v : Word) : subst1 u ≠ 2 :: v := by
  cases u with
  | nil => simp [subst1_nil]
  | cons c t =>
    rcases fin3_cases c with rfl | rfl | rfl <;>
      simp [subst1_cons, S1_val0, S1_val1, S1_val2]

lemma subst1_infix_decomp {w v : Word} (hv : v <:+: subst1 w) :
    (∃ u, u <:+: w ∧ v = subst1 u) ∨
    (∃ u, (2 :: u) <:+: w ∧ v = 2 :: subst1 u) ∨
    (∃ u, (u ++ [2]) <:+: w ∧ v = subst1 u ++ [0]) ∨
    (∃ u, (2 :: u ++ [2]) <:+: w ∧ v = 2 :: subst1 u ++ [0]) := by
  rcases hv with ⟨p, s, hps⟩
  have h1 := subst1_eq_append w p (v ++ s) (by simpa [List.append_assoc] using hps.symm)
  rcases h1 with ⟨w1, w2, rfl, rfl, hy⟩ | ⟨w1, w2, rfl, rfl, hy⟩
  · have h2 := subst1_eq_append w2 v s hy.symm
    rcases h2 with ⟨u, w3, rfl, rfl, rfl⟩ | ⟨u, w3, rfl, rfl, rfl⟩
    · exact Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩))
  · cases v with
    | nil =>
      exact Or.inl ⟨[], List.nil_infix, rfl⟩
    | cons a v' =>
      simp only [List.cons_append, List.cons.injEq] at hy
      rcases hy with ⟨rfl, hy'⟩
      have h2 := subst1_eq_append w2 v' s hy'.symm
      rcases h2 with ⟨u, w3, rfl, rfl, rfl⟩ | ⟨u, w3, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨u, ⟨w1, w3, by simp [List.append_assoc]⟩, rfl⟩))

lemma subst1_eq_append_0_iff {u u' : Word} :
    subst1 u = subst1 u' ++ [0] ↔ u = u' ++ [0] := by
  constructor
  · intro h
    have : subst1 u = subst1 (u' ++ [0]) := by
      simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using h
    exact subst1_inj this
  · rintro rfl
    simp [subst1_append, subst1_cons, S1_val0, subst1_nil]

lemma img1_subst1_iff {L : Word → Prop} (hL : Basic L) (u : Word) :
    img1 L (subst1 u) ↔
      match u.reverse with
      | [] => True
      | 0 :: r => L (r.reverse ++ [0]) ∨ L (r.reverse ++ [2])
      | 1 :: r => L (r.reverse ++ [1])
      | 2 :: r => L (r.reverse ++ [2]) := by
  constructor
  · rintro ⟨w, hw, hin⟩
    rcases subst1_infix_decomp hin with
      ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, hu0, heq⟩
    · have rfl_u := subst1_inj heq
      subst rfl_u
      cases hrev : u.reverse with
      | nil => trivial
      | cons c r =>
        have hu_eq : u = r.reverse ++ [c] := by simpa using congrArg List.reverse hrev
        rcases fin3_cases c with rfl | rfl | rfl
        · dsimp; exact Or.inl (hu_eq ▸ hL.fact hw hu0)
        · dsimp; exact hu_eq ▸ hL.fact hw hu0
        · dsimp; exact hu_eq ▸ hL.fact hw hu0
    · exfalso; exact subst1_not_startsWith2 u (subst1 u0) heq
    · have hu := subst1_eq_append_0_iff.mp heq
      have hrev : u.reverse = 0 :: u0.reverse := by simp [hu]
      rw [hrev]
      simpa using Or.inr (hL.fact hw hu0)
    · exfalso; exact subst1_not_startsWith2 u (subst1 u0 ++ [0]) (by simpa [List.cons_append] using heq)
  · intro h
    cases hrev : u.reverse with
    | nil =>
      have hu : u = [] := by simpa using congrArg List.reverse hrev
      subst hu
      exact ⟨[0], hL.has0, List.nil_infix⟩
    | cons c r =>
      have hu : u = r.reverse ++ [c] := by simpa using congrArg List.reverse hrev
      rw [hrev] at h
      subst hu
      rcases fin3_cases c with rfl | rfl | rfl
      · rcases h with h0 | h2
        · exact ⟨r.reverse ++ [0], h0, List.infix_refl _⟩
        · refine ⟨r.reverse ++ [2], h2, ⟨[], [2], ?_⟩⟩
          simp [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc]
      · exact ⟨r.reverse ++ [1], h, List.infix_refl _⟩
      · exact ⟨r.reverse ++ [2], h, List.infix_refl _⟩

lemma img1_subst1_not_ends0 {L : Word → Prop} (hL : Basic L) {u : Word}
    (h0 : ¬ ∃ u', u = u' ++ [0]) : img1 L (subst1 u) ↔ L u := by
  rw [img1_subst1_iff hL u]
  cases hrev : u.reverse with
  | nil =>
    have hu : u = [] := by simpa using congrArg List.reverse hrev
    subst hu
    simp [hL.has_nil]
  | cons c r =>
    have hu : u = r.reverse ++ [c] := by simpa using congrArg List.reverse hrev
    rcases fin3_cases c with rfl | rfl | rfl
    · exact absurd ⟨r.reverse, hu⟩ h0
    · simp [hu]
    · simp [hu]

lemma img1_subst1_append0 {L : Word → Prop} (hL : Basic L) (u : Word) :
    img1 L (subst1 u ++ [0]) ↔ L (u ++ [0]) ∨ L (u ++ [2]) := by
  have heq : subst1 u ++ [0] = subst1 (u ++ [0]) := by
    simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
  rw [heq, img1_subst1_iff hL (u ++ [0])]
  simp

lemma img1_startsWith2_decomp {L : Word → Prop} {v : Word} :
    img1 L (2 :: v) ↔ ∃ u, v = subst1 u ∧ img1 L (subst1 (2 :: u)) := by
  constructor
  · rintro ⟨w, hw, hin⟩
    rcases subst1_infix_decomp hin with
      ⟨u0, _, heq⟩ | ⟨u0, hu0, heq⟩ | ⟨u0, _, heq⟩ | ⟨u0, hu0, heq⟩
    · exfalso; exact subst1_not_startsWith2 u0 v heq.symm
    · have hv : v = subst1 u0 := (List.cons.inj heq).2
      refine ⟨u0, hv, w, hw, ?_⟩
      exact List.IsInfix.flatMap hu0 _
    · exfalso
      exact subst1_not_startsWith2 (u0 ++ [0]) v
        (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using heq.symm)
    · have hv : v = subst1 (u0 ++ [0]) := by
        have h' : 2 :: v = 2 :: (subst1 u0 ++ [0]) := by simpa [List.cons_append] using heq
        simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using (List.cons.inj h').2
      refine ⟨u0 ++ [0], hv, w, hw, ?_⟩
      have hsub : subst1 (2 :: u0 ++ [2]) <:+: subst1 w := List.IsInfix.flatMap hu0 _
      have h2 : subst1 (2 :: (u0 ++ [0])) <:+: subst1 (2 :: u0 ++ [2]) := by
        refine ⟨[], [2], ?_⟩
        simp [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc]
      exact h2.trans hsub
  · rintro ⟨u, rfl, w, hw, hin⟩
    refine ⟨w, hw, ?_⟩
    have hpre : 2 :: subst1 u <:+: subst1 (2 :: u) := by
      refine ⟨[0], [], ?_⟩
      simp [subst1_cons, S1_val2]
    exact hpre.trans hin

lemma img1_of_not_startsWith2 {L : Word → Prop} {v : Word}
    (hv : img1 L v) (h2 : ¬ ∃ v', v = 2 :: v') : ∃ u, v = subst1 u := by
  rcases hv with ⟨w, _, hin⟩
  rcases subst1_infix_decomp hin with
    ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
  · exact ⟨u, rfl⟩
  · exact absurd ⟨subst1 u, rfl⟩ h2
  · exact ⟨u ++ [0], by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
  · exact absurd ⟨subst1 u ++ [0], by simp [List.cons_append]⟩ h2

lemma img1_startsWith2_left {L : Word → Prop} {v : Word} {a : Letter}
    (hv : img1 L (2 :: v)) : img1 L (a :: 2 :: v) ↔ a = 0 := by
  rcases (img1_startsWith2_decomp).mp hv with ⟨u, rfl, h1⟩
  constructor
  · intro ha
    rcases fin3_cases a with rfl | rfl | rfl
    · rfl
    · exfalso
      have hnot2 : ¬ ∃ t, 1 :: 2 :: subst1 u = 2 :: t := by rintro ⟨t, ht⟩; simp at ht
      rcases img1_of_not_startsWith2 ha hnot2 with ⟨u', hu'⟩
      cases u' with
      | nil => simp [subst1_nil] at hu'
      | cons c u'' =>
        rcases fin3_cases c with rfl | rfl | rfl
        · simp [subst1_cons, S1_val0] at hu'
        · simp [subst1_cons, S1_val1] at hu'
          exact subst1_not_startsWith2 u'' (subst1 u) hu'.symm
        · simp [subst1_cons, S1_val2] at hu'
    · exfalso
      rcases (img1_startsWith2_decomp).mp ha with ⟨u', hu', _⟩
      exact subst1_not_startsWith2 u' (subst1 u) hu'.symm
  · rintro rfl
    simpa [subst1_cons, S1_val2] using h1

lemma img1_basic {L : Word → Prop} (hL : Basic L) : Basic (img1 L) where
  fact := fun ⟨w, hw, h1⟩ h2 => ⟨w, hw, h2.trans h1⟩
  left_ext := by
    rintro v ⟨w, hw, hin⟩
    rcases hL.left_ext hw with ⟨a, ha⟩
    rcases hin with ⟨p, s, hps⟩
    cases p with
    | nil =>
      have hne : S1 a ≠ [] := by rcases fin3_cases a with rfl | rfl | rfl <;> decide
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨c, r, hcr⟩
      have hSa : S1 a = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
      refine ⟨c, a :: w, ha, r.reverse, s, ?_⟩
      simp [subst1_cons, hSa, ← hps, List.append_assoc]
    | cons a0 p' =>
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a0 p')) with ⟨d, r', hdr⟩
      have hp : a0 :: p' = r'.reverse ++ [d] := by simpa using congrArg List.reverse hdr
      refine ⟨d, w, hw, r'.reverse, s, ?_⟩
      rw [← hps, hp]; simp [List.append_assoc]
  right_ext := by
    rintro v ⟨w, hw, hin⟩
    rcases hL.right_ext hw with ⟨b, hb⟩
    rcases hin with ⟨p, s, hps⟩
    cases s with
    | nil =>
      have hne : S1 b ≠ [] := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
      rcases List.exists_cons_of_ne_nil hne with ⟨c, s', hcs⟩
      refine ⟨c, w ++ [b], hb, p, s', ?_⟩
      simp [subst1_append, subst1_cons, subst1_nil, hcs, ← hps, List.append_assoc]
    | cons c s' =>
      exact ⟨c, w, hw, p, s', by simpa [List.append_assoc] using hps⟩
  has0 := ⟨[0], hL.has0, ⟨[], [], rfl⟩⟩
  has1 := ⟨[1], hL.has1, ⟨[], [], rfl⟩⟩
  has2 := ⟨[2], hL.has2, ⟨[0], [], rfl⟩⟩
  has02 := ⟨[2], hL.has2, ⟨[], [], rfl⟩⟩

/-! ### Extensions, mVal, F0Val, F1Val and exact dipole identities -/

open Classical in
noncomputable def Lset (L : Word → Prop) (w : Word) : Finset Letter :=
  Finset.univ.filter fun a => L (a :: w)

open Classical in
noncomputable def Rset (L : Word → Prop) (w : Word) : Finset Letter :=
  Finset.univ.filter fun b => L (w ++ [b])

open Classical in
noncomputable def Bset (L : Word → Prop) (w : Word) : Finset (Letter × Letter) :=
  (Finset.univ : Finset (Letter × Letter)).filter fun p => L (p.1 :: w ++ [p.2])

open Classical in
noncomputable def mVal (L : Word → Prop) (w : Word) : ℤ :=
  if L w then ((Bset L w).card : ℤ) - (Lset L w).card - (Rset L w).card + 1 else 0

open Classical in
noncomputable def F0Val (L : Word → Prop) (w : Word) : ℤ :=
  if L (1 :: w) ∧ L (2 :: w) then ((Rset L (1 :: w) ∩ Rset L (2 :: w)).card : ℤ) - 1 else 0

open Classical in
noncomputable def F1Val (L : Word → Prop) (w : Word) : ℤ :=
  if L (w ++ [0]) ∧ L (w ++ [2]) then ((Lset L (w ++ [0]) ∩ Lset L (w ++ [2])).card : ℤ) - 1 else 0

lemma mVal_eq_zero_of_not_mem {L : Word → Prop} {w : Word} (h : ¬ L w) : mVal L w = 0 := by
  simp [mVal, h]

lemma Rset_empty_of_not_mem {L : Word → Prop} (hL : Basic L) {w : Word} (hw : ¬ L w) :
    Rset L w = ∅ := by
  classical
  ext b
  simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hb
  exact hw (hL.fact hb ⟨[], [b], by simp⟩)

lemma Lset_empty_of_not_mem {L : Word → Prop} (hL : Basic L) {w : Word} (hw : ¬ L w) :
    Lset L w = ∅ := by
  classical
  ext a
  simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro ha
  exact hw (hL.fact ha ⟨[a], [], by simp⟩)

lemma card_Bset_eq_sum_Rset {L : Word → Prop} (hL : Basic L) (w : Word) :
    (Bset L w).card = ∑ a ∈ Lset L w, (Rset L (a :: w)).card := by
  classical
  have h1 : Bset L w = (Lset L w).biUnion fun a => (Rset L (a :: w)).image (fun b => (a, b)) := by
    ext ⟨a, b⟩
    simp only [Bset, Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hab
      refine ⟨a, hL.fact hab ⟨[], [b], by simp⟩, b, hab, rfl, rfl⟩
    · rintro ⟨a', _, b', hab', rfl, rfl⟩
      exact hab'
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  · intro a1 _ a2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

lemma card_Bset_eq_sum_Rset_three {L : Word → Prop} (hL : Basic L) (w : Word) :
    (Bset L w).card = (Rset L (0 :: w)).card + (Rset L (1 :: w)).card + (Rset L (2 :: w)).card := by
  classical
  rw [card_Bset_eq_sum_Rset hL w]
  have hsum : ∑ a ∈ Lset L w, (Rset L (a :: w)).card = ∑ a : Letter, (Rset L (a :: w)).card := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have hnot : ¬ L (a :: w) := by simpa [Lset] using ha
    simp [Rset_empty_of_not_mem hL hnot]
  rw [hsum, sum_fin3]

lemma card_Bset_eq_sum_Lset {L : Word → Prop} (hL : Basic L) (w : Word) :
    (Bset L w).card = ∑ b ∈ Rset L w, (Lset L (w ++ [b])).card := by
  classical
  have h1 : Bset L w = (Rset L w).biUnion fun b => (Lset L (w ++ [b])).image (fun a => (a, b)) := by
    ext ⟨a, b⟩
    simp only [Bset, Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hab
      refine ⟨b, hL.fact hab ⟨[a], [], by simp⟩, a, by simpa using hab, rfl, rfl⟩
    · rintro ⟨b', _, a', hab', rfl, rfl⟩
      simpa using hab'
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  · intro b1 _ b2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

lemma card_Bset_eq_sum_Lset_three {L : Word → Prop} (hL : Basic L) (w : Word) :
    (Bset L w).card = (Lset L (w ++ [0])).card + (Lset L (w ++ [1])).card + (Lset L (w ++ [2])).card := by
  classical
  rw [card_Bset_eq_sum_Lset hL w]
  have hsum : ∑ b ∈ Rset L w, (Lset L (w ++ [b])).card = ∑ b : Letter, (Lset L (w ++ [b])).card := by
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    have hnot : ¬ L (w ++ [b]) := by simpa [Rset] using hb
    simp [Lset_empty_of_not_mem hL hnot]
  rw [hsum, sum_fin3]

lemma Rset_eq_biUnion_Lset {L : Word → Prop} (hL : Basic L) (w : Word) :
    Rset L w = (Lset L w).biUnion fun a => Rset L (a :: w) := by
  classical
  ext b
  simp only [Rset, Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hb
    rcases hL.left_ext hb with ⟨a, ha⟩
    exact ⟨a, hL.fact ha ⟨[], [b], by simp⟩, ha⟩
  · rintro ⟨a, _, ha⟩
    exact hL.fact ha ⟨[a], [], by simp⟩

lemma Lset_eq_biUnion_Rset {L : Word → Prop} (hL : Basic L) (w : Word) :
    Lset L w = (Rset L w).biUnion fun b => Lset L (w ++ [b]) := by
  classical
  ext a
  simp only [Rset, Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro ha
    rcases hL.right_ext ha with ⟨b, hb⟩
    exact ⟨b, hL.fact hb ⟨[a], [], by simp⟩, by simpa using hb⟩
  · rintro ⟨b, _, hb⟩
    exact hL.fact (by simpa using hb) ⟨[], [b], by simp⟩

lemma mVal_eq_zero_of_card_Rset_eq_one {L : Word → Prop} (hL : Basic L) {w : Word}
    (hw : L w) (hR : (Rset L w).card = 1) : mVal L w = 0 := by
  classical
  rcases Finset.card_eq_one.mp hR with ⟨b, hb⟩
  have hB : (Bset L w).card = (Lset L w).card := by
    rw [card_Bset_eq_sum_Lset hL w, hb, Finset.sum_singleton]
    have hL_eq : Lset L w = Lset L (w ++ [b]) := by
      rw [Lset_eq_biUnion_Rset hL w, hb, Finset.singleton_biUnion]
    rw [hL_eq]
  simp [mVal, hw, hB, hR]

lemma mVal_eq_zero_of_card_Lset_eq_one {L : Word → Prop} (hL : Basic L) {w : Word}
    (hw : L w) (hLeft : (Lset L w).card = 1) : mVal L w = 0 := by
  classical
  rcases Finset.card_eq_one.mp hLeft with ⟨a, ha⟩
  have hB : (Bset L w).card = (Rset L w).card := by
    rw [card_Bset_eq_sum_Rset hL w, ha, Finset.sum_singleton]
    have hR_eq : Rset L w = Rset L (a :: w) := by
      rw [Rset_eq_biUnion_Lset hL w, ha, Finset.singleton_biUnion]
    rw [hR_eq]
  simp [mVal, hw, hB, hLeft]

lemma mVal_img0_endsWith0 {L : Word → Prop} (hL : Basic L) (v : Word) :
    mVal (img0 L) (v ++ [0]) = 0 := by
  classical
  by_cases hv : img0 L (v ++ [0])
  · apply mVal_eq_zero_of_card_Rset_eq_one (img0_basic hL) hv
    have hR : Rset (img0 L) (v ++ [0]) = {2} := by
      ext b
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact img0_endsWith0_right hv
    simp [hR]
  · exact mVal_eq_zero_of_not_mem hv

lemma mVal_img1_startsWith2 {L : Word → Prop} (hL : Basic L) (v : Word) :
    mVal (img1 L) (2 :: v) = 0 := by
  classical
  by_cases hv : img1 L (2 :: v)
  · apply mVal_eq_zero_of_card_Lset_eq_one (img1_basic hL) hv
    have hLeft : Lset (img1 L) (2 :: v) = {0} := by
      ext a
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact img1_startsWith2_left hv
    simp [hLeft]
  · exact mVal_eq_zero_of_not_mem hv

/-! Bijection `phi0` on right extensions under `S0` -/

def phi0 : Letter ≃ Letter where
  toFun c := if c = 0 then 1 else if c = 1 then 0 else 2
  invFun c := if c = 0 then 1 else if c = 1 then 0 else 2
  left_inv c := by fin_cases c <;> rfl
  right_inv c := by fin_cases c <;> rfl

lemma phi0_0 : phi0 0 = 1 := rfl
lemma phi0_1 : phi0 1 = 0 := rfl
lemma phi0_2 : phi0 2 = 2 := rfl

lemma img0_subst0_right_letter {L : Word → Prop} (u : Word) (c : Letter) :
    img0 L (subst0 u ++ [phi0 c]) ↔ img0 L (subst0 (u ++ [c])) := by
  rcases fin3_cases c with rfl | rfl | rfl
  · simp [phi0_0, subst0_append, subst0_cons, S0_val0, subst0_nil]
  · rw [phi0_1, img0_endsWith0_decomp]
    constructor
    · rintro ⟨u', hu', h1⟩
      have := subst0_inj hu'
      subst this
      exact h1
    · intro h1
      exact ⟨u, rfl, h1⟩
  · simp [phi0_2, subst0_append, subst0_cons, S0_val2, subst0_nil]

lemma Rset_img0_subst0 {L : Word → Prop} (hL : Basic L) (u : Word) :
    Rset (img0 L) (subst0 u) =
      (match u with
       | [] => Finset.univ
       | 0 :: u' => Rset L (0 :: u')
       | 1 :: u' => Rset L (1 :: u')
       | 2 :: u' => Rset L (1 :: u') ∪ Rset L (2 :: u')).image phi0 := by
  classical
  ext b
  rw [Finset.mem_image]
  constructor
  · intro hb
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨phi0.symm b, ?_, phi0.apply_symm_apply b⟩
    have hb' : img0 L (subst0 u ++ [phi0 (phi0.symm b)]) := by simpa using hb
    rw [img0_subst0_right_letter u (phi0.symm b), img0_subst0_iff hL] at hb'
    cases u with
    | nil => simp
    | cons a u' =>
      rcases fin3_cases a with rfl | rfl | rfl
      · simpa [Rset] using hb'
      · simpa [Rset] using hb'
      · simpa [Rset] using hb'
  · rintro ⟨c, hc, rfl⟩
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [img0_subst0_right_letter u c, img0_subst0_iff hL]
    cases u with
    | nil =>
      rcases fin3_cases c with rfl | rfl | rfl
      · exact hL.has0
      · exact hL.has1
      · exact Or.inr hL.has2
    | cons a u' =>
      rcases fin3_cases a with rfl | rfl | rfl
      · simpa [Rset] using hc
      · simpa [Rset] using hc
      · simpa [Rset] using hc

lemma card_Rset_img0_subst0 {L : Word → Prop} (hL : Basic L) (u : Word) :
    (Rset (img0 L) (subst0 u)).card =
      (match u with
       | [] => (Finset.univ : Finset Letter)
       | 0 :: u' => Rset L (0 :: u')
       | 1 :: u' => Rset L (1 :: u')
       | 2 :: u' => Rset L (1 :: u') ∪ Rset L (2 :: u')).card := by
  rw [Rset_img0_subst0 hL u, Finset.card_image_of_injective _ phi0.injective]

/-! Clean arithmetic helper for merging two branches -/

lemma merge_card_int {P1 P2 : Prop} [Decidable P1] [Decidable P2]
    {S1 S2 : Finset Letter}
    (h1 : ¬ P1 → S1 = ∅) (h2 : ¬ P2 → S2 = ∅) :
    ((S1 ∪ S2).card : ℤ) - (if P1 ∨ P2 then 1 else 0) =
      (S1.card : ℤ) + (S2.card : ℤ) - (if P1 then 1 else 0) - (if P2 then 1 else 0) -
        (if P1 ∧ P2 then ((S1 ∩ S2).card : ℤ) - 1 else 0) := by
  have huc := Finset.card_union_add_card_inter S1 S2
  by_cases hp1 : P1 <;> by_cases hp2 : P2
  · simp only [hp1, hp2, or_self, and_self, ↓reduceIte]; omega
  · have he : S2 = ∅ := h2 hp2
    simp only [hp1, hp2, he, Finset.union_empty, Finset.card_empty, true_or, and_false, ↓reduceIte]
    omega
  · have he : S1 = ∅ := h1 hp1
    simp only [hp1, hp2, he, Finset.empty_union, Finset.card_empty, or_true, false_and, ↓reduceIte]
    omega
  · have he1 : S1 = ∅ := h1 hp1
    have he2 : S2 = ∅ := h2 hp2
    simp only [hp1, hp2, he1, he2, Finset.empty_union, Finset.card_empty, or_self, and_self, ↓reduceIte]
    omega

/-! Exact dipole identity for S0 (all u : Word) -/

lemma mVal_img0_subst0 {L : Word → Prop} (hL : Basic L) (u : Word) :
    mVal (img0 L) (subst0 u) =
      mVal L u - F0Val L u + (match u with | 2 :: u' => F0Val L u' | _ => 0) := by
  classical
  have hL0 : Basic (img0 L) := img0_basic hL
  cases u with
  | nil =>
    have hLset : (Lset L []).card = 3 := by
      rw [Lset, card_filter_fin3]; simp [hL.has0, hL.has1, hL.has2]
    have hRset : (Rset L []).card = 3 := by
      rw [Rset, card_filter_fin3]; simp [hL.has0, hL.has1, hL.has2]
    have hLset0 : (Lset (img0 L) []).card = 3 := by
      rw [Lset, card_filter_fin3]; simp [hL0.has0, hL0.has1, hL0.has2]
    have hRset0 : (Rset (img0 L) []).card = 3 := by
      rw [Rset, card_filter_fin3]; simp [hL0.has0, hL0.has1, hL0.has2]
    have hB := card_Bset_eq_sum_Rset_three hL []
    have hB0 := card_Bset_eq_sum_Rset_three hL0 []
    have hR0_0 : (Rset (img0 L) [0]).card = 1 := by
      have : Rset (img0 L) [0] = {2} := by
        ext b
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact img0_endsWith0_right (v := []) hL0.has0
      simp [this]
    have hR0_1 : (Rset (img0 L) [1]).card = (Rset L [0]).card := by
      simpa [subst0_cons, S0_val0, subst0_nil] using card_Rset_img0_subst0 hL [0]
    have hR0_2 : (Rset (img0 L) [2]).card = (Rset L [1] ∪ Rset L [2]).card := by
      simpa [subst0_cons, S0_val2, subst0_nil] using card_Rset_img0_subst0 hL [2]
    have huc := Finset.card_union_add_card_inter (Rset L [1]) (Rset L [2])
    simp only [mVal, F0Val, subst0_nil, hL.has_nil, hL0.has_nil, hL.has1, hL.has2, and_self,
      ↓reduceIte, hLset, hRset, hLset0, hRset0, hB, hB0, hR0_0, hR0_1, hR0_2]
    omega
  | cons c u' =>
    rcases fin3_cases c with rfl | rfl | rfl
    · -- u = 0 :: u'
      by_cases hu : L (0 :: u')
      · have hiu : img0 L (subst0 (0 :: u')) := (img0_subst0_iff hL (0 :: u')).mpr hu
        have h0_not : ¬ img0 L (0 :: subst0 (0 :: u')) := by
          intro h0
          have h0' : img0 L ([] ++ [0] ++ [1]) :=
            hL0.fact h0 ⟨[], subst0 u', by simp [subst0_cons, S0_val0]⟩
          have heq := (img0_endsWith0_right (v := []) hL0.has0).mp h0'
          exact absurd heq (by decide)
        have h1_mem : img0 L (1 :: subst0 (0 :: u')) ↔ L (0 :: 0 :: u') := by
          simpa [subst0_cons, S0_val0] using img0_subst0_iff hL (0 :: 0 :: u')
        have h2_mem : img0 L (2 :: subst0 (0 :: u')) ↔ L (1 :: 0 :: u') ∨ L (2 :: 0 :: u') := by
          simpa [subst0_cons, S0_val2] using img0_subst0_iff hL (2 :: 0 :: u')
        have hR0e : (Rset (img0 L) (0 :: subst0 (0 :: u'))).card = 0 := by
          simp [Rset_empty_of_not_mem hL0 h0_not]
        have hR1 : (Rset (img0 L) (1 :: subst0 (0 :: u'))).card = (Rset L (0 :: 0 :: u')).card := by
          simpa [subst0_cons, S0_val0] using card_Rset_img0_subst0 hL (0 :: 0 :: u')
        have hR2 : (Rset (img0 L) (2 :: subst0 (0 :: u'))).card =
            (Rset L (1 :: 0 :: u') ∪ Rset L (2 :: 0 :: u')).card := by
          simpa [subst0_cons, S0_val2] using card_Rset_img0_subst0 hL (2 :: 0 :: u')
        have hRu : (Rset (img0 L) (subst0 (0 :: u'))).card = (Rset L (0 :: u')).card :=
          card_Rset_img0_subst0 hL (0 :: u')
        have hB := card_Bset_eq_sum_Rset_three hL (0 :: u')
        have hB0 := card_Bset_eq_sum_Rset_three hL0 (subst0 (0 :: u'))
        have hLcard : (Lset L (0 :: u')).card =
            (if L (0 :: 0 :: u') then 1 else 0) + (if L (1 :: 0 :: u') then 1 else 0) +
              (if L (2 :: 0 :: u') then 1 else 0) := card_filter_fin3 _
        have hL0card : (Lset (img0 L) (subst0 (0 :: u'))).card =
            (if L (0 :: 0 :: u') then 1 else 0) +
              (if L (1 :: 0 :: u') ∨ L (2 :: 0 :: u') then 1 else 0) := by
          rw [Lset, card_filter_fin3]; simp [h0_not, h1_mem, h2_mem]
        have hmerge := merge_card_int
          (P1 := L (1 :: 0 :: u')) (P2 := L (2 :: 0 :: u'))
          (S1 := Rset L (1 :: 0 :: u')) (S2 := Rset L (2 :: 0 :: u'))
          (Rset_empty_of_not_mem hL) (Rset_empty_of_not_mem hL)
        rw [mVal, mVal, F0Val, if_pos hiu, if_pos hu, hB, hB0, hR0e, hR1, hR2, hRu, hLcard, hL0card]
        push_cast; linarith
      · have hiu : ¬ img0 L (subst0 (0 :: u')) := by rw [img0_subst0_iff hL]; exact hu
        have h12 : ¬ (L (1 :: 0 :: u') ∧ L (2 :: 0 :: u')) := fun h => hu (hL.fact h.1 ⟨[1], [], by simp⟩)
        simp [mVal, F0Val, hu, hiu, h12]
    · -- u = 1 :: u'
      by_cases hu : L (1 :: u')
      · have hiu : img0 L (subst0 (1 :: u')) := (img0_subst0_iff hL (1 :: u')).mpr hu
        have h0_not : ¬ img0 L (0 :: subst0 (1 :: u')) := by
          intro h0
          have h0' : img0 L ([] ++ [0] ++ [0]) :=
            hL0.fact h0 ⟨[], 2 :: subst0 u', by simp [subst0_cons, S0_val1]⟩
          have heq := (img0_endsWith0_right (v := []) hL0.has0).mp h0'
          exact absurd heq (by decide)
        have h1_mem : img0 L (1 :: subst0 (1 :: u')) ↔ L (0 :: 1 :: u') := by
          simpa [subst0_cons, S0_val0] using img0_subst0_iff hL (0 :: 1 :: u')
        have h2_mem : img0 L (2 :: subst0 (1 :: u')) ↔ L (1 :: 1 :: u') ∨ L (2 :: 1 :: u') := by
          simpa [subst0_cons, S0_val2] using img0_subst0_iff hL (2 :: 1 :: u')
        have hR0e : (Rset (img0 L) (0 :: subst0 (1 :: u'))).card = 0 := by
          simp [Rset_empty_of_not_mem hL0 h0_not]
        have hR1 : (Rset (img0 L) (1 :: subst0 (1 :: u'))).card = (Rset L (0 :: 1 :: u')).card := by
          simpa [subst0_cons, S0_val0] using card_Rset_img0_subst0 hL (0 :: 1 :: u')
        have hR2 : (Rset (img0 L) (2 :: subst0 (1 :: u'))).card =
            (Rset L (1 :: 1 :: u') ∪ Rset L (2 :: 1 :: u')).card := by
          simpa [subst0_cons, S0_val2] using card_Rset_img0_subst0 hL (2 :: 1 :: u')
        have hRu : (Rset (img0 L) (subst0 (1 :: u'))).card = (Rset L (1 :: u')).card :=
          card_Rset_img0_subst0 hL (1 :: u')
        have hB := card_Bset_eq_sum_Rset_three hL (1 :: u')
        have hB0 := card_Bset_eq_sum_Rset_three hL0 (subst0 (1 :: u'))
        have hLcard : (Lset L (1 :: u')).card =
            (if L (0 :: 1 :: u') then 1 else 0) + (if L (1 :: 1 :: u') then 1 else 0) +
              (if L (2 :: 1 :: u') then 1 else 0) := card_filter_fin3 _
        have hL0card : (Lset (img0 L) (subst0 (1 :: u'))).card =
            (if L (0 :: 1 :: u') then 1 else 0) +
              (if L (1 :: 1 :: u') ∨ L (2 :: 1 :: u') then 1 else 0) := by
          rw [Lset, card_filter_fin3]; simp [h0_not, h1_mem, h2_mem]
        have hmerge := merge_card_int
          (P1 := L (1 :: 1 :: u')) (P2 := L (2 :: 1 :: u'))
          (S1 := Rset L (1 :: 1 :: u')) (S2 := Rset L (2 :: 1 :: u'))
          (Rset_empty_of_not_mem hL) (Rset_empty_of_not_mem hL)
        rw [mVal, mVal, F0Val, if_pos hiu, if_pos hu, hB, hB0, hR0e, hR1, hR2, hRu, hLcard, hL0card]
        push_cast; linarith
      · have hiu : ¬ img0 L (subst0 (1 :: u')) := by rw [img0_subst0_iff hL]; exact hu
        have h12 : ¬ (L (1 :: 1 :: u') ∧ L (2 :: 1 :: u')) := fun h => hu (hL.fact h.1 ⟨[1], [], by simp⟩)
        simp [mVal, F0Val, hu, hiu, h12]
    · -- u = 2 :: u'
      have h0_mem : img0 L (0 :: subst0 (2 :: u')) ↔ L (1 :: u') := by
        simpa [subst0_cons, S0_val1, S0_val2] using img0_subst0_iff hL (1 :: u')
      have h1_mem : img0 L (1 :: subst0 (2 :: u')) ↔ L (0 :: 2 :: u') := by
        simpa [subst0_cons, S0_val0] using img0_subst0_iff hL (0 :: 2 :: u')
      have h2_mem : img0 L (2 :: subst0 (2 :: u')) ↔ L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') := by
        simpa [subst0_cons, S0_val2] using img0_subst0_iff hL (2 :: 2 :: u')
      by_cases h2u : L (2 :: u')
      · have hiu : img0 L (subst0 (2 :: u')) := (img0_subst0_iff hL (2 :: u')).mpr (Or.inr h2u)
        have hR0 : (Rset (img0 L) (0 :: subst0 (2 :: u'))).card = (Rset L (1 :: u')).card := by
          simpa [subst0_cons, S0_val1, S0_val2] using card_Rset_img0_subst0 hL (1 :: u')
        have hR1 : (Rset (img0 L) (1 :: subst0 (2 :: u'))).card = (Rset L (0 :: 2 :: u')).card := by
          simpa [subst0_cons, S0_val0] using card_Rset_img0_subst0 hL (0 :: 2 :: u')
        have hR2 : (Rset (img0 L) (2 :: subst0 (2 :: u'))).card =
            (Rset L (1 :: 2 :: u') ∪ Rset L (2 :: 2 :: u')).card := by
          simpa [subst0_cons, S0_val2] using card_Rset_img0_subst0 hL (2 :: 2 :: u')
        have hRu : (Rset (img0 L) (subst0 (2 :: u'))).card =
            (Rset L (1 :: u') ∪ Rset L (2 :: u')).card :=
          card_Rset_img0_subst0 hL (2 :: u')
        have hB := card_Bset_eq_sum_Rset_three hL (2 :: u')
        have hB0 := card_Bset_eq_sum_Rset_three hL0 (subst0 (2 :: u'))
        have hLcard : (Lset L (2 :: u')).card =
            (if L (0 :: 2 :: u') then 1 else 0) + (if L (1 :: 2 :: u') then 1 else 0) +
              (if L (2 :: 2 :: u') then 1 else 0) := card_filter_fin3 _
        have hL0card : (Lset (img0 L) (subst0 (2 :: u'))).card =
            (if L (1 :: u') then 1 else 0) + (if L (0 :: 2 :: u') then 1 else 0) +
              (if L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') then 1 else 0) := by
          rw [Lset, card_filter_fin3]; simp [h0_mem, h1_mem, h2_mem]
        have hmerge1 := merge_card_int
          (P1 := L (1 :: u')) (P2 := L (2 :: u'))
          (S1 := Rset L (1 :: u')) (S2 := Rset L (2 :: u'))
          (Rset_empty_of_not_mem hL) (Rset_empty_of_not_mem hL)
        have hmerge2 := merge_card_int
          (P1 := L (1 :: 2 :: u')) (P2 := L (2 :: 2 :: u'))
          (S1 := Rset L (1 :: 2 :: u')) (S2 := Rset L (2 :: 2 :: u'))
          (Rset_empty_of_not_mem hL) (Rset_empty_of_not_mem hL)
        change mVal (img0 L) (subst0 (2 :: u')) = mVal L (2 :: u') - F0Val L (2 :: u') + F0Val L u'
        rw [mVal, mVal, F0Val, F0Val, if_pos hiu, if_pos h2u, hB, hB0, hR0, hR1, hR2, hRu, hLcard, hL0card]
        simp only [h2u, and_true, or_true, ↓reduceIte] at hmerge1 ⊢
        push_cast; linarith
      · have h12u : ¬ (L (1 :: u') ∧ L (2 :: u')) := fun h => h2u h.2
        have h122 : ¬ (L (1 :: 2 :: u') ∧ L (2 :: 2 :: u')) := fun h => h2u (hL.fact h.1 ⟨[1], [], by simp⟩)
        have h02u : ¬ L (0 :: 2 :: u') := fun h => h2u (hL.fact h ⟨[0], [], by simp⟩)
        have h12u' : ¬ L (1 :: 2 :: u') := fun h => h2u (hL.fact h ⟨[1], [], by simp⟩)
        have h22u' : ¬ L (2 :: 2 :: u') := fun h => h2u (hL.fact h ⟨[2], [], by simp⟩)
        change mVal (img0 L) (subst0 (2 :: u')) = mVal L (2 :: u') - F0Val L (2 :: u') + F0Val L u'
        by_cases h1u : L (1 :: u')
        · have hiu : img0 L (subst0 (2 :: u')) := (img0_subst0_iff hL (2 :: u')).mpr (Or.inl h1u)
          have hL0eq : Lset (img0 L) (subst0 (2 :: u')) = {0} := by
            ext a
            rcases fin3_cases a with rfl | rfl | rfl
            · simp [Lset, h0_mem, h1u]
            · simp [Lset, h1_mem, h02u]
            · simp [Lset, h2_mem, h12u', h22u']
          have hm0 : mVal (img0 L) (subst0 (2 :: u')) = 0 :=
            mVal_eq_zero_of_card_Lset_eq_one hL0 hiu (by simp [hL0eq])
          rw [hm0, mVal, F0Val, F0Val, if_neg h2u, if_neg h122, if_neg h12u]; ring
        · have hiu : ¬ img0 L (subst0 (2 :: u')) := by
            rw [img0_subst0_iff hL]; exact not_or.mpr ⟨h1u, h2u⟩
          rw [mVal, mVal, F0Val, F0Val, if_neg hiu, if_neg h2u, if_neg h122, if_neg h12u]; ring

/-! Exact dipole identity for S1 (all u : Word) -/

lemma Lset_img1_subst1 {L : Word → Prop} (hL : Basic L) (u : Word) :
    Lset (img1 L) (subst1 u) =
      match u.reverse with
      | [] => Finset.univ
      | 0 :: r => Lset L (r.reverse ++ [0]) ∪ Lset L (r.reverse ++ [2])
      | 1 :: r => Lset L (r.reverse ++ [1])
      | 2 :: r => Lset L (r.reverse ++ [2]) := by
  classical
  ext a
  simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : img1 L (a :: subst1 u) ↔ img1 L (subst1 (a :: u)) := by
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [subst1_cons, S1_val0]
    · simp [subst1_cons, S1_val1]
    · rw [img1_startsWith2_decomp]
      constructor
      · rintro ⟨u', hu', h1⟩
        have := subst1_inj hu'
        subst this
        exact h1
      · intro h1
        exact ⟨u, rfl, h1⟩
  rw [hmem, img1_subst1_iff hL (a :: u)]
  cases hrev : u.reverse with
  | nil =>
    have hu : u = [] := by simpa using congrArg List.reverse hrev
    subst hu
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Finset.mem_univ, iff_true]
    rcases fin3_cases a with rfl | rfl | rfl
    · exact Or.inl hL.has0
    · exact hL.has1
    · exact hL.has2
  | cons c r =>
    have hrev' : (a :: u).reverse = c :: (r ++ [a]) := by
      simp [List.reverse_cons, hrev]
    rw [hrev']
    rcases fin3_cases c with rfl | rfl | rfl
    · simp [List.reverse_append]
    · simp [List.reverse_append]
    · simp [List.reverse_append]

lemma mVal_img1_subst1 {L : Word → Prop} (hL : Basic L) (u : Word) :
    mVal (img1 L) (subst1 u) =
      mVal L u - F1Val L u +
        (match u.reverse with | 0 :: r => F1Val L r.reverse | _ => 0) := by
  classical
  have hL1 : Basic (img1 L) := img1_basic hL
  cases hrev : u.reverse with
  | nil =>
    have hu : u = [] := by simpa using congrArg List.reverse hrev
    subst hu
    have hLset : (Lset L []).card = 3 := by
      rw [Lset, card_filter_fin3]; simp [hL.has0, hL.has1, hL.has2]
    have hRset : (Rset L []).card = 3 := by
      rw [Rset, card_filter_fin3]; simp [hL.has0, hL.has1, hL.has2]
    have hLset1 : (Lset (img1 L) []).card = 3 := by
      rw [Lset, card_filter_fin3]; simp [hL1.has0, hL1.has1, hL1.has2]
    have hRset1 : (Rset (img1 L) []).card = 3 := by
      rw [Rset, card_filter_fin3]; simp [hL1.has0, hL1.has1, hL1.has2]
    have hB := card_Bset_eq_sum_Lset_three hL []
    have hB1 := card_Bset_eq_sum_Lset_three hL1 []
    have hL1_2 : (Lset (img1 L) [2]).card = 1 := by
      have : Lset (img1 L) [2] = {0} := by
        ext a
        simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact img1_startsWith2_left (v := []) hL1.has2
      simp [this]
    have hL1_1 : (Lset (img1 L) [1]).card = (Lset L [1]).card := by
      simpa [subst1_cons, S1_val1, subst1_nil] using congrArg Finset.card (Lset_img1_subst1 hL [1])
    have hL1_0 : (Lset (img1 L) [0]).card = (Lset L [0] ∪ Lset L [2]).card := by
      simpa [subst1_cons, S1_val0, subst1_nil] using congrArg Finset.card (Lset_img1_subst1 hL [0])
    have huc := Finset.card_union_add_card_inter (Lset L [0]) (Lset L [2])
    simp only [mVal, F1Val, subst1_nil, List.nil_append, hL.has_nil, hL1.has_nil, hL.has0, hL.has2,
      and_self, ↓reduceIte, hLset, hRset, hLset1, hRset1, hB, hB1, hL1_0, hL1_1, hL1_2]
    omega
  | cons c r =>
    have hu_eq : u = r.reverse ++ [c] := by simpa using congrArg List.reverse hrev
    set u' := r.reverse
    subst hu_eq
    rcases fin3_cases c with rfl | rfl | rfl
    · -- u = u' ++ [0]
      have h0_mem : img1 L (subst1 (u' ++ [0]) ++ [0]) ↔
          L (u' ++ [0] ++ [0]) ∨ L (u' ++ [0] ++ [2]) := img1_subst1_append0 hL (u' ++ [0])
      have h1_mem : img1 L (subst1 (u' ++ [0]) ++ [1]) ↔ L (u' ++ [0] ++ [1]) := by
        have heq : subst1 (u' ++ [0]) ++ [1] = subst1 (u' ++ [0] ++ [1]) := by
          simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
        rw [heq, img1_subst1_iff hL]; simp
      have h2_mem : img1 L (subst1 (u' ++ [0]) ++ [2]) ↔ L (u' ++ [2]) := by
        have heq : subst1 (u' ++ [0]) ++ [2] = subst1 (u' ++ [2]) := by
          simp [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc]
        rw [heq, img1_subst1_iff hL]; simp
      by_cases hu0 : L (u' ++ [0])
      · have hiu : img1 L (subst1 (u' ++ [0])) := by rw [img1_subst1_iff hL]; simp [hu0]
        have hL0 : (Lset (img1 L) (subst1 (u' ++ [0]) ++ [0])).card =
            (Lset L (u' ++ [0] ++ [0]) ∪ Lset L (u' ++ [0] ++ [2])).card := by
          have heq : subst1 (u' ++ [0]) ++ [0] = subst1 (u' ++ [0] ++ [0]) := by
            simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL1' : (Lset (img1 L) (subst1 (u' ++ [0]) ++ [1])).card = (Lset L (u' ++ [0] ++ [1])).card := by
          have heq : subst1 (u' ++ [0]) ++ [1] = subst1 (u' ++ [0] ++ [1]) := by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL2 : (Lset (img1 L) (subst1 (u' ++ [0]) ++ [2])).card = (Lset L (u' ++ [2])).card := by
          have heq : subst1 (u' ++ [0]) ++ [2] = subst1 (u' ++ [2]) := by
            simp [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc]
          rw [heq, Lset_img1_subst1 hL]; simp
        have hLu : (Lset (img1 L) (subst1 (u' ++ [0]))).card =
            (Lset L (u' ++ [0]) ∪ Lset L (u' ++ [2])).card := by
          rw [Lset_img1_subst1 hL]; simp
        have hB := card_Bset_eq_sum_Lset_three hL (u' ++ [0])
        have hB1 := card_Bset_eq_sum_Lset_three hL1 (subst1 (u' ++ [0]))
        have hRcard : (Rset L (u' ++ [0])).card =
            (if L (u' ++ [0] ++ [0]) then 1 else 0) + (if L (u' ++ [0] ++ [1]) then 1 else 0) +
              (if L (u' ++ [0] ++ [2]) then 1 else 0) := card_filter_fin3 _
        have hR1card : (Rset (img1 L) (subst1 (u' ++ [0]))).card =
            (if L (u' ++ [0] ++ [0]) ∨ L (u' ++ [0] ++ [2]) then 1 else 0) +
              (if L (u' ++ [0] ++ [1]) then 1 else 0) + (if L (u' ++ [2]) then 1 else 0) := by
          rw [Rset, card_filter_fin3]; simp only [h0_mem, h1_mem, h2_mem]
        have hmerge1 := merge_card_int
          (P1 := L (u' ++ [0])) (P2 := L (u' ++ [2]))
          (S1 := Lset L (u' ++ [0])) (S2 := Lset L (u' ++ [2]))
          (Lset_empty_of_not_mem hL) (Lset_empty_of_not_mem hL)
        have hmerge2 := merge_card_int
          (P1 := L (u' ++ [0] ++ [0])) (P2 := L (u' ++ [0] ++ [2]))
          (S1 := Lset L (u' ++ [0] ++ [0])) (S2 := Lset L (u' ++ [0] ++ [2]))
          (Lset_empty_of_not_mem hL) (Lset_empty_of_not_mem hL)
        change mVal (img1 L) (subst1 (u' ++ [0])) = mVal L (u' ++ [0]) - F1Val L (u' ++ [0]) + F1Val L u'
        rw [mVal, mVal, F1Val, F1Val]
        rw [if_pos hiu, if_pos hu0, hB, hB1, hL0, hL1', hL2, hLu, hRcard, hR1card]
        simp only [hu0, true_and, true_or, ↓reduceIte] at hmerge1 ⊢
        push_cast; linarith
      · have h02u : ¬ (L (u' ++ [0]) ∧ L (u' ++ [2])) := fun h => hu0 h.1
        have h020 : ¬ (L (u' ++ [0] ++ [0]) ∧ L (u' ++ [0] ++ [2])) :=
          fun h => hu0 (hL.fact h.1 ⟨[], [0], by simp⟩)
        have ha0 : ¬ L (u' ++ [0] ++ [0]) := fun h => hu0 (hL.fact h ⟨[], [0], by simp⟩)
        have ha1 : ¬ L (u' ++ [0] ++ [1]) := fun h => hu0 (hL.fact h ⟨[], [1], by simp⟩)
        have ha2 : ¬ L (u' ++ [0] ++ [2]) := fun h => hu0 (hL.fact h ⟨[], [2], by simp⟩)
        change mVal (img1 L) (subst1 (u' ++ [0])) = mVal L (u' ++ [0]) - F1Val L (u' ++ [0]) + F1Val L u'
        by_cases hu2 : L (u' ++ [2])
        · have hiu : img1 L (subst1 (u' ++ [0])) := by rw [img1_subst1_iff hL]; simp [hu2]
          have hR1eq : Rset (img1 L) (subst1 (u' ++ [0])) = {2} := by
            ext b
            rcases fin3_cases b with rfl | rfl | rfl
            · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                h0_mem, ha0, ha2, or_self, false_iff]; decide
            · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                h1_mem, ha1, false_iff]; decide
            · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                h2_mem, hu2]
          have hm1 : mVal (img1 L) (subst1 (u' ++ [0])) = 0 :=
            mVal_eq_zero_of_card_Rset_eq_one hL1 hiu (by simp [hR1eq])
          rw [hm1, mVal, F1Val, F1Val, if_neg hu0, if_neg h020, if_neg h02u]
          ring
        · have hiu : ¬ img1 L (subst1 (u' ++ [0])) := by
            rw [img1_subst1_iff hL]; simp [hu0, hu2]
          rw [mVal, mVal, F1Val, F1Val, if_neg hiu, if_neg hu0, if_neg h020, if_neg h02u]
          ring
    · -- u = u' ++ [1]
      change mVal (img1 L) (subst1 (u' ++ [1])) = mVal L (u' ++ [1]) - F1Val L (u' ++ [1]) + 0
      by_cases hu : L (u' ++ [1])
      · have hiu : img1 L (subst1 (u' ++ [1])) := by rw [img1_subst1_iff hL]; simp [hu]
        have h2_not : ¬ img1 L (subst1 (u' ++ [1]) ++ [2]) := by
          intro h2
          have h2' : img1 L (1 :: 2 :: []) :=
            hL1.fact h2 ⟨subst1 u', [], by simp [subst1_append, subst1_cons, S1_val1, subst1_nil, List.append_assoc]⟩
          have heq := (img1_startsWith2_left (v := []) hL1.has2).mp h2'
          exact absurd heq (by decide)
        have h0_mem : img1 L (subst1 (u' ++ [1]) ++ [0]) ↔
            L (u' ++ [1] ++ [0]) ∨ L (u' ++ [1] ++ [2]) := img1_subst1_append0 hL (u' ++ [1])
        have h1_mem : img1 L (subst1 (u' ++ [1]) ++ [1]) ↔ L (u' ++ [1] ++ [1]) := by
          have heq : subst1 (u' ++ [1]) ++ [1] = subst1 (u' ++ [1] ++ [1]) := by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
          rw [heq, img1_subst1_iff hL]; simp
        have hL0 : (Lset (img1 L) (subst1 (u' ++ [1]) ++ [0])).card =
            (Lset L (u' ++ [1] ++ [0]) ∪ Lset L (u' ++ [1] ++ [2])).card := by
          have heq : subst1 (u' ++ [1]) ++ [0] = subst1 (u' ++ [1] ++ [0]) := by
            simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL1' : (Lset (img1 L) (subst1 (u' ++ [1]) ++ [1])).card = (Lset L (u' ++ [1] ++ [1])).card := by
          have heq : subst1 (u' ++ [1]) ++ [1] = subst1 (u' ++ [1] ++ [1]) := by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL2e : (Lset (img1 L) (subst1 (u' ++ [1]) ++ [2])).card = 0 := by
          simp [Lset_empty_of_not_mem hL1 h2_not]
        have hLu : (Lset (img1 L) (subst1 (u' ++ [1]))).card = (Lset L (u' ++ [1])).card := by
          rw [Lset_img1_subst1 hL]; simp
        have hB := card_Bset_eq_sum_Lset_three hL (u' ++ [1])
        have hB1 := card_Bset_eq_sum_Lset_three hL1 (subst1 (u' ++ [1]))
        have hRcard : (Rset L (u' ++ [1])).card =
            (if L (u' ++ [1] ++ [0]) then 1 else 0) + (if L (u' ++ [1] ++ [1]) then 1 else 0) +
              (if L (u' ++ [1] ++ [2]) then 1 else 0) := card_filter_fin3 _
        have hR1card : (Rset (img1 L) (subst1 (u' ++ [1]))).card =
            (if L (u' ++ [1] ++ [0]) ∨ L (u' ++ [1] ++ [2]) then 1 else 0) +
              (if L (u' ++ [1] ++ [1]) then 1 else 0) := by
          rw [Rset, card_filter_fin3]; simp only [h0_mem, h1_mem, h2_not, ↓reduceIte, add_zero]
        have hmerge := merge_card_int
          (P1 := L (u' ++ [1] ++ [0])) (P2 := L (u' ++ [1] ++ [2]))
          (S1 := Lset L (u' ++ [1] ++ [0])) (S2 := Lset L (u' ++ [1] ++ [2]))
          (Lset_empty_of_not_mem hL) (Lset_empty_of_not_mem hL)
        rw [mVal, mVal, F1Val, if_pos hiu, if_pos hu, hB, hB1, hL0, hL1', hL2e, hLu, hRcard, hR1card]
        push_cast; linarith
      · have hiu : ¬ img1 L (subst1 (u' ++ [1])) := by rw [img1_subst1_iff hL]; simp [hu]
        have h02 : ¬ (L (u' ++ [1] ++ [0]) ∧ L (u' ++ [1] ++ [2])) :=
          fun h => hu (hL.fact h.1 ⟨[], [0], by simp⟩)
        rw [mVal, mVal, F1Val, if_neg hiu, if_neg hu, if_neg h02]
        ring
    · -- u = u' ++ [2]
      change mVal (img1 L) (subst1 (u' ++ [2])) = mVal L (u' ++ [2]) - F1Val L (u' ++ [2]) + 0
      by_cases hu : L (u' ++ [2])
      · have hiu : img1 L (subst1 (u' ++ [2])) := by rw [img1_subst1_iff hL]; simp [hu]
        have h2_not : ¬ img1 L (subst1 (u' ++ [2]) ++ [2]) := by
          intro h2
          have h2' : img1 L (2 :: 2 :: []) :=
            hL1.fact h2 ⟨subst1 u' ++ [0], [], by simp [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc]⟩
          have heq := (img1_startsWith2_left (v := []) hL1.has2).mp h2'
          exact absurd heq (by decide)
        have h0_mem : img1 L (subst1 (u' ++ [2]) ++ [0]) ↔
            L (u' ++ [2] ++ [0]) ∨ L (u' ++ [2] ++ [2]) := img1_subst1_append0 hL (u' ++ [2])
        have h1_mem : img1 L (subst1 (u' ++ [2]) ++ [1]) ↔ L (u' ++ [2] ++ [1]) := by
          have heq : subst1 (u' ++ [2]) ++ [1] = subst1 (u' ++ [2] ++ [1]) := by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
          rw [heq, img1_subst1_iff hL]; simp
        have hL0 : (Lset (img1 L) (subst1 (u' ++ [2]) ++ [0])).card =
            (Lset L (u' ++ [2] ++ [0]) ∪ Lset L (u' ++ [2] ++ [2])).card := by
          have heq : subst1 (u' ++ [2]) ++ [0] = subst1 (u' ++ [2] ++ [0]) := by
            simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL1' : (Lset (img1 L) (subst1 (u' ++ [2]) ++ [1])).card = (Lset L (u' ++ [2] ++ [1])).card := by
          have heq : subst1 (u' ++ [2]) ++ [1] = subst1 (u' ++ [2] ++ [1]) := by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
          rw [heq, Lset_img1_subst1 hL]; simp [List.append_assoc]
        have hL2e : (Lset (img1 L) (subst1 (u' ++ [2]) ++ [2])).card = 0 := by
          simp [Lset_empty_of_not_mem hL1 h2_not]
        have hLu : (Lset (img1 L) (subst1 (u' ++ [2]))).card = (Lset L (u' ++ [2])).card := by
          rw [Lset_img1_subst1 hL]; simp
        have hB := card_Bset_eq_sum_Lset_three hL (u' ++ [2])
        have hB1 := card_Bset_eq_sum_Lset_three hL1 (subst1 (u' ++ [2]))
        have hRcard : (Rset L (u' ++ [2])).card =
            (if L (u' ++ [2] ++ [0]) then 1 else 0) + (if L (u' ++ [2] ++ [1]) then 1 else 0) +
              (if L (u' ++ [2] ++ [2]) then 1 else 0) := card_filter_fin3 _
        have hR1card : (Rset (img1 L) (subst1 (u' ++ [2]))).card =
            (if L (u' ++ [2] ++ [0]) ∨ L (u' ++ [2] ++ [2]) then 1 else 0) +
              (if L (u' ++ [2] ++ [1]) then 1 else 0) := by
          rw [Rset, card_filter_fin3]; simp only [h0_mem, h1_mem, h2_not, ↓reduceIte, add_zero]
        have hmerge := merge_card_int
          (P1 := L (u' ++ [2] ++ [0])) (P2 := L (u' ++ [2] ++ [2]))
          (S1 := Lset L (u' ++ [2] ++ [0])) (S2 := Lset L (u' ++ [2] ++ [2]))
          (Lset_empty_of_not_mem hL) (Lset_empty_of_not_mem hL)
        rw [mVal, mVal, F1Val, if_pos hiu, if_pos hu, hB, hB1, hL0, hL1', hL2e, hLu, hRcard, hR1card]
        push_cast; linarith
      · have hiu : ¬ img1 L (subst1 (u' ++ [2])) := by rw [img1_subst1_iff hL]; simp [hu]
        have h02 : ¬ (L (u' ++ [2] ++ [0]) ∧ L (u' ++ [2] ++ [2])) :=
          fun h => hu (hL.fact h.1 ⟨[], [0], by simp⟩)
        rw [mVal, mVal, F1Val, if_neg hiu, if_neg hu, if_neg h02]
        ring

/-! ### Desubstitution helpers for `img0` and `img1` -/

lemma img0_no_00 {L : Word → Prop} (hL : Basic L) : ¬ img0 L [0, 0] := by
  intro h
  have hL0 := img0_basic hL
  have heq := (img0_endsWith0_right (v := []) hL0.has0).mp h
  exact absurd heq (by decide)

lemma img0_no_01 {L : Word → Prop} (hL : Basic L) : ¬ img0 L [0, 1] := by
  intro h
  have hL0 := img0_basic hL
  have heq := (img0_endsWith0_right (v := []) hL0.has0).mp h
  exact absurd heq (by decide)

lemma img1_no_12 {L : Word → Prop} (hL : Basic L) : ¬ img1 L [1, 2] := by
  intro h
  have hL1 := img1_basic hL
  have heq := (img1_startsWith2_left (v := []) hL1.has2).mp h
  exact absurd heq (by decide)

lemma img1_no_22 {L : Word → Prop} (hL : Basic L) : ¬ img1 L [2, 2] := by
  intro h
  have hL1 := img1_basic hL
  have heq := (img1_startsWith2_left (v := []) hL1.has2).mp h
  exact absurd heq (by decide)

lemma img1_has_00 {L : Word → Prop} (hL : Basic L) : img1 L [0, 0] :=
  ⟨[0, 2], hL.has02, ⟨[], [2], rfl⟩⟩

lemma img0_has_12 {L : Word → Prop} (hL : Basic L) : img0 L [1, 2] :=
  ⟨[0, 2], hL.has02, ⟨[], [], rfl⟩⟩

lemma img0_not_ends0_of_0 {L : Word → Prop} (hL : Basic L) {v : Word}
    (h : img0 L (v ++ [0])) : ¬ ∃ t, v = t ++ [0] := by
  rintro ⟨t, rfl⟩
  exact img0_no_00 hL ((img0_basic hL).fact h ⟨t, [], by simp [List.append_assoc]⟩)

lemma img0_not_ends0_of_1 {L : Word → Prop} (hL : Basic L) {v : Word}
    (h : img0 L (v ++ [1])) : ¬ ∃ t, v = t ++ [0] := by
  rintro ⟨t, rfl⟩
  exact img0_no_01 hL ((img0_basic hL).fact h ⟨t, [], by simp [List.append_assoc]⟩)

lemma img0_subst0_1_c {L : Word → Prop} (hL : Basic L) (u : Word) (c : Letter) :
    img0 L (1 :: subst0 u ++ [phi0 c]) ↔ L (0 :: u ++ [c]) := by
  have h1 : 1 :: subst0 u ++ [phi0 c] = subst0 (0 :: u) ++ [phi0 c] := by simp [subst0_cons, S0_val0]
  rw [h1, img0_subst0_right_letter, img0_subst0_iff hL]
  rfl

lemma img0_subst0_2_c {L : Word → Prop} (hL : Basic L) (u : Word) (c : Letter) :
    img0 L (2 :: subst0 u ++ [phi0 c]) ↔ L (1 :: u ++ [c]) ∨ L (2 :: u ++ [c]) := by
  have h1 : 2 :: subst0 u ++ [phi0 c] = subst0 (2 :: u) ++ [phi0 c] := by simp [subst0_cons, S0_val2]
  rw [h1, img0_subst0_right_letter, img0_subst0_iff hL]
  rfl

lemma img0_subst0_02_c {L : Word → Prop} (hL : Basic L) (u : Word) (c : Letter) :
    img0 L (0 :: 2 :: subst0 u ++ [phi0 c]) ↔ L (1 :: u ++ [c]) := by
  have h1 : 0 :: 2 :: subst0 u ++ [phi0 c] = subst0 (1 :: u) ++ [phi0 c] := by
    simp [subst0_cons, S0_val1]
  rw [h1, img0_subst0_right_letter, img0_subst0_iff hL]
  rfl

lemma img0_subst0_12_c {L : Word → Prop} (hL : Basic L) (u : Word) (c : Letter) :
    img0 L (1 :: 2 :: subst0 u ++ [phi0 c]) ↔ L (0 :: 2 :: u ++ [c]) := by
  simpa [subst0_cons, S0_val2] using img0_subst0_1_c hL (2 :: u) c

lemma img0_subst0_22_c {L : Word → Prop} (hL : Basic L) (u : Word) (c : Letter) :
    img0 L (2 :: 2 :: subst0 u ++ [phi0 c]) ↔ L (1 :: 2 :: u ++ [c]) ∨ L (2 :: 2 :: u ++ [c]) := by
  simpa [subst0_cons, S0_val2] using img0_subst0_2_c hL (2 :: u) c

lemma img0_0_subst0_cases {L : Word → Prop} (hL : Basic L) {u : Word}
    (h : img0 L (0 :: subst0 u)) : u = [] ∨ ∃ u', u = 2 :: u' ∧ L (1 :: u') := by
  cases u with
  | nil => exact Or.inl rfl
  | cons a u' =>
    rcases fin3_cases a with rfl | rfl | rfl
    · exfalso
      exact img0_no_01 hL ((img0_basic hL).fact h ⟨[], subst0 u', by simp [subst0_cons, S0_val0]⟩)
    · exfalso
      exact img0_no_00 hL ((img0_basic hL).fact h ⟨[], 2 :: subst0 u', by simp [subst0_cons, S0_val1]⟩)
    · refine Or.inr ⟨u', rfl, ?_⟩
      have heq : 0 :: subst0 (2 :: u') = subst0 (1 :: u') := by simp [subst0_cons, S0_val1, S0_val2]
      rw [heq] at h
      exact (img0_subst0_iff hL (1 :: u')).mp h

lemma img1_cons_subst1 {L : Word → Prop} (a : Letter) (u : Word) :
    img1 L (a :: subst1 u) ↔ img1 L (subst1 (a :: u)) := by
  rcases fin3_cases a with rfl | rfl | rfl
  · simp [subst1_cons, S1_val0]
  · simp [subst1_cons, S1_val1]
  · rw [img1_startsWith2_decomp]
    constructor
    · rintro ⟨u', hu', h1⟩; have := subst1_inj hu'; subst this; exact h1
    · intro h1; exact ⟨u, rfl, h1⟩

lemma img1_not_starts2_of_1 {L : Word → Prop} (hL : Basic L) {v : Word}
    (h : img1 L (1 :: v)) : ¬ ∃ t, v = 2 :: t := by
  rintro ⟨t, rfl⟩
  exact img1_no_12 hL ((img1_basic hL).fact h ⟨[], t, by simp⟩)

lemma img1_not_starts2_of_2 {L : Word → Prop} (hL : Basic L) {v : Word}
    (h : img1 L (2 :: v)) : ¬ ∃ t, v = 2 :: t := by
  rintro ⟨t, rfl⟩
  exact img1_no_22 hL ((img1_basic hL).fact h ⟨[], t, by simp⟩)

lemma img1_no_01 {L : Word → Prop} (hL : Basic L) (hc0 : ¬ L [0, 1]) : ¬ img1 L [0, 1] := by
  intro h
  have h' : img1 L (subst1 [0, 1]) := h
  rw [img1_subst1_iff hL [0, 1]] at h'
  exact hc0 h'

lemma img1_not_ends0_of_1 {L : Word → Prop} (hL : Basic L) (hc0 : ¬ L [0, 1]) {v : Word}
    (h : img1 L (v ++ [1])) : ¬ ∃ t, v = t ++ [0] := by
  rintro ⟨t, rfl⟩
  exact img1_no_01 hL hc0 ((img1_basic hL).fact h ⟨t, [], by simp [List.append_assoc]⟩)

lemma img1_a_subst1_0 {L : Word → Prop} (hL : Basic L) (a : Letter) (u : Word) :
    img1 L (a :: subst1 u ++ [0]) ↔ L (a :: u ++ [0]) ∨ L (a :: u ++ [2]) := by
  have heq : a :: subst1 u ++ [0] = a :: subst1 (u ++ [0]) := by
    simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
  rw [heq, img1_cons_subst1, img1_subst1_iff hL]
  simp

lemma img1_a_subst1_1 {L : Word → Prop} (hL : Basic L) (a : Letter) (u : Word) :
    img1 L (a :: subst1 u ++ [1]) ↔ L (a :: u ++ [1]) := by
  have heq : a :: subst1 u ++ [1] = a :: subst1 (u ++ [1]) := by
    simp [subst1_append, subst1_cons, S1_val1, subst1_nil]
  rw [heq, img1_cons_subst1, img1_subst1_iff hL]
  simp

lemma img1_a_subst1_0_2 {L : Word → Prop} (hL : Basic L) (a : Letter) (u : Word) :
    img1 L (a :: (subst1 u ++ [0]) ++ [2]) ↔ L (a :: u ++ [2]) := by
  have heq : a :: (subst1 u ++ [0]) ++ [2] = a :: subst1 (u ++ [2]) := by
    simp [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc]
  rw [heq, img1_cons_subst1, img1_subst1_iff hL]
  simp

lemma img1_a_subst1_2_cases {L : Word → Prop} (hL : Basic L) {a : Letter} {u : Word}
    (h : img1 L (a :: subst1 u ++ [2])) :
    (a = 0 ∧ u = []) ∨ ∃ u', u = u' ++ [0] ∧ L (a :: u' ++ [2]) := by
  cases u using List.reverseRecOn with
  | nil =>
    simp only [subst1_nil] at h
    rcases fin3_cases a with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h (img1_no_12 hL)
    · exact absurd h (img1_no_22 hL)
  | append_singleton u' c =>
    rcases fin3_cases c with rfl | rfl | rfl
    · refine Or.inr ⟨u', rfl, ?_⟩
      have heq : a :: subst1 (u' ++ [0]) ++ [2] = a :: (subst1 u' ++ [0]) ++ [2] := by
        simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
      rw [heq, img1_a_subst1_0_2 hL] at h
      exact h
    · exfalso
      have h12 : img1 L [1, 2] :=
        (img1_basic hL).fact h ⟨a :: subst1 u', [], by
          simp [subst1_append, subst1_cons, S1_val1, subst1_nil, List.append_assoc]⟩
      exact img1_no_12 hL h12
    · exfalso
      have h22 : img1 L [2, 2] :=
        (img1_basic hL).fact h ⟨a :: subst1 u' ++ [0], [], by
          simp [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc]⟩
      exact img1_no_22 hL h22

/-! ### Forbidden local patterns (`Forb`) and preservation under `S0` and `S1` -/

structure Forb (L : Word → Prop) : Prop where
  c0 : ¬ L [0, 1]
  c1 : ∀ w, ¬ (L (0 :: w ++ [1]) ∧ L (2 :: w))
  c3 : ∀ w, ¬ (L (1 :: w ++ [0]) ∧ (L (1 :: 2 :: w) ∨ L (2 :: 2 :: w)))
  no00_12 : ∀ w, ¬ (L (0 :: w ++ [0]) ∧ (L (1 :: w ++ [2]) ∨ L (2 :: w ++ [2])))
  no11_22 : ∀ w, ¬ (L (1 :: w ++ [1]) ∧ L (2 :: w ++ [2]))
  d0 : ∀ w, ¬ (L (0 :: w ++ [1]) ∧ L (0 :: w ++ [2]))
  d1 : ∀ w, ¬ (L (1 :: w ++ [0]) ∧ L (1 :: w ++ [2]))
  c6 : ∀ w, ¬ (L (0 :: w ++ [1]) ∧ L (1 :: w ++ [2]))
  c6s : ∀ w, ¬ (L (1 :: w ++ [0]) ∧ L (2 :: w ++ [2]))
  c7 : ∀ w, L (0 :: w ++ [0]) → L (0 :: w ++ [2]) → (L (1 :: w) ∨ L (2 :: w)) →
    L (1 :: w ++ [0]) ∨ L (2 :: w ++ [0])
  c7p : ∀ w, L (1 :: w ++ [1]) → L (1 :: w ++ [2]) → L (2 :: w) → L (2 :: w ++ [1])
  e1 : ∀ w, L (0 :: w ++ [2]) → L (2 :: w ++ [0]) → L (0 :: w ++ [0]) ∨ L (1 :: w ++ [2])
  e1p : ∀ w, L (1 :: w ++ [2]) → (L (1 :: 2 :: w ++ [1]) ∨ L (2 :: 2 :: w ++ [1])) →
    L (1 :: w ++ [1]) ∨ L (0 :: 2 :: w ++ [2])
  e2 : ∀ w, L (0 :: w ++ [2]) → L (1 :: w ++ [0]) → L (1 :: w ++ [1]) → L (0 :: w ++ [0])
  e2p : ∀ w, L (1 :: w ++ [2]) → L (0 :: 2 :: w ++ [0]) → L (0 :: 2 :: w ++ [1]) → L (1 :: w ++ [1])

lemma Forb_img0 {L : Word → Prop} (hL : Basic L) (hF : Forb L) : Forb (img0 L) := by
  have hL0 := img0_basic hL
  refine
    { c0 := img0_no_01 hL
      c1 := ?_
      c3 := ?_
      no00_12 := ?_
      no11_22 := ?_
      d0 := ?_
      d1 := ?_
      c6 := ?_
      c6s := ?_
      c7 := ?_
      c7p := ?_
      e1 := ?_
      e1p := ?_
      e2 := ?_
      e2p := ?_ }
  · -- c1: ¬(0v1 ∧ 2v)
    rintro v ⟨h01, h2v⟩
    have hv1 : img0 L (v ++ [1]) := hL0.drop_left h01
    rcases img0_of_not_endsWith0 (hL0.drop_left h2v) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    have h0v : img0 L (0 :: subst0 u) := hL0.drop_right h01
    rcases img0_0_subst0_cases hL h0v with rfl | ⟨u', rfl, _⟩
    · exact img0_no_01 hL h01
    · have h1u0 : L (1 :: u' ++ [0]) := (img0_subst0_02_c hL u' 0).mp h01
      have h22 : L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') := by
        simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h2v
      exact hF.c3 u' ⟨h1u0, h22⟩
  · -- c3: ¬(1v0 ∧ (12v ∨ 22v))
    rintro v ⟨h10, h2v⟩
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h10
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    have h0u1 : L (0 :: u ++ [1]) := (img0_subst0_1_c hL u 1).mp h10
    have h2u : L (2 :: u) := by
      rcases h2v with h12 | h22
      · have h02 : L (0 :: 2 :: u) := by
          simpa [subst0_cons, S0_val0, S0_val2] using (img0_subst0_iff hL (0 :: 2 :: u)).mp h12
        exact hL.drop_left h02
      · have h122 : L (1 :: 2 :: u) ∨ L (2 :: 2 :: u) := by
          simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u)).mp h22
        rcases h122 with h | h
        · exact hL.drop_left h
        · exact hL.drop_left h
    exact hF.c1 u ⟨h0u1, h2u⟩
  · -- no00_12: ¬(0v0 ∧ (1v2 ∨ 2v2))
    rintro v ⟨h00, h12⟩
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h00
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h00) with rfl | ⟨u', rfl, _⟩
    · exact img0_no_00 hL h00
    · have h1u1 : L (1 :: u' ++ [1]) := (img0_subst0_02_c hL u' 1).mp h00
      have h2u2 : L (2 :: u' ++ [2]) := by
        rcases h12 with h1v2 | h2v2
        · exact hL.drop_left ((img0_subst0_12_c hL u' 2).mp h1v2)
        · rcases (img0_subst0_22_c hL u' 2).mp h2v2 with h | h
          · exact hL.drop_left h
          · exact hL.drop_left h
      exact hF.no11_22 u' ⟨h1u1, h2u2⟩
  · -- no11_22: ¬(1v1 ∧ 2v2)
    rintro v ⟨h11, h22⟩
    have hv1 : img0 L (v ++ [1]) := hL0.drop_left h11
    rcases img0_of_not_endsWith0 (hL0.drop_right hv1) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    exact hF.no00_12 u ⟨(img0_subst0_1_c hL u 0).mp h11, (img0_subst0_2_c hL u 2).mp h22⟩
  · -- d0: ¬(0v1 ∧ 0v2)
    rintro v ⟨h01, h02⟩
    have hv1 : img0 L (v ++ [1]) := hL0.drop_left h01
    rcases img0_of_not_endsWith0 (hL0.drop_right hv1) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h01) with rfl | ⟨u', rfl, _⟩
    · exact img0_no_01 hL h01
    · exact hF.d1 u' ⟨(img0_subst0_02_c hL u' 0).mp h01, (img0_subst0_02_c hL u' 2).mp h02⟩
  · -- d1: ¬(1v0 ∧ 1v2)
    rintro v ⟨h10, h12⟩
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h10
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    exact hF.d0 u ⟨(img0_subst0_1_c hL u 1).mp h10, (img0_subst0_1_c hL u 2).mp h12⟩
  · -- c6: ¬(0v1 ∧ 1v2)
    rintro v ⟨h01, h12⟩
    have hv1 : img0 L (v ++ [1]) := hL0.drop_left h01
    rcases img0_of_not_endsWith0 (hL0.drop_right hv1) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h01) with rfl | ⟨u', rfl, _⟩
    · exact img0_no_01 hL h01
    · exact hF.c6s u' ⟨(img0_subst0_02_c hL u' 0).mp h01, hL.drop_left ((img0_subst0_12_c hL u' 2).mp h12)⟩
  · -- c6s: ¬(1v0 ∧ 2v2)
    rintro v ⟨h10, h22⟩
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h10
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    have h0u1 : L (0 :: u ++ [1]) := (img0_subst0_1_c hL u 1).mp h10
    rcases (img0_subst0_2_c hL u 2).mp h22 with h1u2 | h2u2
    · exact hF.c6 u ⟨h0u1, h1u2⟩
    · exact hF.c1 u ⟨h0u1, hL.drop_right (w := 2 :: u) h2u2⟩
  · -- c7: 0v0 → 0v2 → (1v ∨ 2v) → 1v0 ∨ 2v0
    intro v h00 h02 h12
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h00
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h00) with rfl | ⟨u', rfl, _⟩
    · exact absurd h00 (img0_no_00 hL)
    · have h1u1 : L (1 :: u' ++ [1]) := (img0_subst0_02_c hL u' 1).mp h00
      have h1u2 : L (1 :: u' ++ [2]) := (img0_subst0_02_c hL u' 2).mp h02
      have h2u : L (2 :: u') := by
        rcases h12 with h1v | h2v
        · have h02u : L (0 :: 2 :: u') := by
            simpa [subst0_cons, S0_val0, S0_val2] using (img0_subst0_iff hL (0 :: 2 :: u')).mp h1v
          exact hL.drop_left h02u
        · have h122 : L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') := by
            simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h2v
          rcases h122 with h | h
          · exact hL.drop_left h
          · exact hL.drop_left h
      have h2u1 : L (2 :: u' ++ [1]) := hF.c7p u' h1u1 h1u2 h2u
      rcases hL.left_ext h2u1 with ⟨a, ha⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inl ((img0_subst0_12_c hL u' 1).mpr ha)
      · exact Or.inr ((img0_subst0_22_c hL u' 1).mpr (Or.inl ha))
      · exact Or.inr ((img0_subst0_22_c hL u' 1).mpr (Or.inr ha))
  · -- c7p: 1v1 → 1v2 → 2v → 2v1
    intro v h11 h12 h2v
    have hv1 : img0 L (v ++ [1]) := hL0.drop_left h11
    rcases img0_of_not_endsWith0 (hL0.drop_right hv1) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    have h0u0 : L (0 :: u ++ [0]) := (img0_subst0_1_c hL u 0).mp h11
    have h0u2 : L (0 :: u ++ [2]) := (img0_subst0_1_c hL u 2).mp h12
    have h12u : L (1 :: u) ∨ L (2 :: u) := by
      simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: u)).mp h2v
    exact (img0_subst0_2_c hL u 0).mpr (hF.c7 u h0u0 h0u2 h12u)
  · -- e1: 0v2 → 2v0 → 0v0 ∨ 1v2
    intro v h02 h20
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h20
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h02) with rfl | ⟨u', rfl, _⟩
    · exact Or.inr (img0_has_12 hL)
    · have h1u2 : L (1 :: u' ++ [2]) := (img0_subst0_02_c hL u' 2).mp h02
      have h12u1 : L (1 :: 2 :: u' ++ [1]) ∨ L (2 :: 2 :: u' ++ [1]) := (img0_subst0_22_c hL u' 1).mp h20
      rcases hF.e1p u' h1u2 h12u1 with h1u1 | h02u2
      · exact Or.inl ((img0_subst0_02_c hL u' 1).mpr h1u1)
      · exact Or.inr ((img0_subst0_12_c hL u' 2).mpr h02u2)
  · -- e1p: 1v2 → (12v1 ∨ 22v1) → 1v1 ∨ 02v2
    intro v h12 h21
    have hv1 : img0 L (v ++ [1]) := by
      rcases h21 with h | h
      · exact hL0.drop_left (hL0.drop_left h)
      · exact hL0.drop_left (hL0.drop_left h)
    rcases img0_of_not_endsWith0 (hL0.drop_right hv1) (img0_not_ends0_of_1 hL hv1) with ⟨u, rfl⟩
    have h0u2 : L (0 :: u ++ [2]) := (img0_subst0_1_c hL u 2).mp h12
    have h2u0 : L (2 :: u ++ [0]) := by
      rcases h21 with h | h
      · exact hL.drop_left ((img0_subst0_12_c hL u 0).mp h)
      · rcases (img0_subst0_22_c hL u 0).mp h with ha | ha
        · exact hL.drop_left ha
        · exact hL.drop_left ha
    rcases hF.e1 u h0u2 h2u0 with h0u0 | h1u2
    · exact Or.inl ((img0_subst0_1_c hL u 0).mpr h0u0)
    · exact Or.inr ((img0_subst0_02_c hL u 2).mpr h1u2)
  · -- e2: 0v2 → 1v0 → 1v1 → 0v0
    intro v h02 h10 h11
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left h10
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h02) with rfl | ⟨u', rfl, _⟩
    · exfalso
      have h01 : L [0, 1] := (img0_subst0_1_c hL [] 1).mp h10
      exact hF.c0 h01
    · have h1u2 : L (1 :: u' ++ [2]) := (img0_subst0_02_c hL u' 2).mp h02
      have h02u1 : L (0 :: 2 :: u' ++ [1]) := (img0_subst0_12_c hL u' 1).mp h10
      have h02u0 : L (0 :: 2 :: u' ++ [0]) := (img0_subst0_12_c hL u' 0).mp h11
      exact (img0_subst0_02_c hL u' 1).mpr (hF.e2p u' h1u2 h02u0 h02u1)
  · -- e2p: 1v2 → 02v0 → 02v1 → 1v1
    intro v h12 h020 h021
    have hv0 : img0 L (v ++ [0]) := hL0.drop_left (hL0.drop_left h020)
    rcases img0_of_not_endsWith0 (hL0.drop_right hv0) (img0_not_ends0_of_0 hL hv0) with ⟨u, rfl⟩
    have h0u2 : L (0 :: u ++ [2]) := (img0_subst0_1_c hL u 2).mp h12
    have h1u1 : L (1 :: u ++ [1]) := (img0_subst0_02_c hL u 1).mp h020
    have h1u0 : L (1 :: u ++ [0]) := (img0_subst0_02_c hL u 0).mp h021
    exact (img0_subst0_1_c hL u 0).mpr (hF.e2 u h0u2 h1u0 h1u1)

lemma Forb_img1 {L : Word → Prop} (hL : Basic L) (hF : Forb L) : Forb (img1 L) := by
  have hL1 := img1_basic hL
  refine
    { c0 := img1_no_01 hL hF.c0
      c1 := ?_
      c3 := ?_
      no00_12 := ?_
      no11_22 := ?_
      d0 := ?_
      d1 := ?_
      c6 := ?_
      c6s := ?_
      c7 := ?_
      c7p := ?_
      e1 := ?_
      e1p := ?_
      e2 := ?_
      e2p := ?_ }
  · -- c1: ¬(0v1 ∧ 2v)
    rintro v ⟨h01, h2v⟩
    rcases img1_of_not_startsWith2 (hL1.drop_left h2v) (img1_not_starts2_of_2 hL h2v) with ⟨u, rfl⟩
    have h0u1 : L (0 :: u ++ [1]) := (img1_a_subst1_1 hL 0 u).mp h01
    have h2u : L (2 :: u) := by
      have hnot0 : ¬ ∃ t, u = t ++ [0] := by
        rintro ⟨t, rfl⟩
        exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h01)
          ⟨subst1 t, by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
      rw [img1_cons_subst1] at h2v
      exact (img1_subst1_not_ends0 hL (by
        rintro ⟨t, ht⟩
        cases t with
        | nil => simp at ht
        | cons b t' => exact hnot0 ⟨t', (List.cons.inj ht).2⟩)).mp h2v
    exact hF.c1 u ⟨h0u1, h2u⟩
  · -- c3: vacuous since 12, 22 ∉ img1 L
    rintro v ⟨_, h12 | h22⟩
    · exact img1_no_12 hL (hL1.fact h12 ⟨[], v, by simp⟩)
    · exact img1_no_22 hL (hL1.fact h22 ⟨[], v, by simp⟩)
  · -- no00_12: ¬(0v0 ∧ (1v2 ∨ 2v2))
    rintro v ⟨h00, h12⟩
    have hnot2 : ¬ ∃ t, v = 2 :: t := by
      rcases h12 with h | h
      · exact img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h)
      · exact img1_not_starts2_of_2 hL (hL1.drop_right (w := 2 :: v) h)
    rcases img1_of_not_startsWith2 (hL1.drop_both h00) hnot2 with ⟨u, rfl⟩
    have h12' : ∃ u', u = u' ++ [0] ∧ (L (1 :: u' ++ [2]) ∨ L (2 :: u' ++ [2])) := by
      rcases h12 with h | h
      · rcases img1_a_subst1_2_cases hL h with ⟨h0, _⟩ | ⟨u', rfl, h'⟩
        · exact absurd h0 (by decide)
        · exact ⟨u', rfl, Or.inl h'⟩
      · rcases img1_a_subst1_2_cases hL h with ⟨h0, _⟩ | ⟨u', rfl, h'⟩
        · exact absurd h0 (by decide)
        · exact ⟨u', rfl, Or.inr h'⟩
    rcases h12' with ⟨u', rfl, hu'⟩
    have h0u0 : L (0 :: u' ++ [0]) := by
      rcases (img1_a_subst1_0 hL 0 (u' ++ [0])).mp h00 with h | h
      · exact hL.drop_right (w := 0 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
      · exact hL.drop_right (w := 0 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
    exact hF.no00_12 u' ⟨h0u0, hu'⟩
  · -- no11_22: ¬(1v1 ∧ 2v2)
    rintro v ⟨h11, h22⟩
    rcases img1_of_not_startsWith2 (hL1.drop_both h22)
      (img1_not_starts2_of_2 hL (hL1.drop_right (w := 2 :: v) h22)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h22 with ⟨h0, _⟩ | ⟨u', rfl, _⟩
    · exact absurd h0 (by decide)
    · exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h11)
        ⟨subst1 u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
  · -- d0: ¬(0v1 ∧ 0v2)
    rintro v ⟨h01, h02⟩
    by_cases hv : v = []
    · subst hv; exact img1_no_01 hL hF.c0 h01
    · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hv) with ⟨c, r, hcr⟩
      have hv_eq : v = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
      subst hv_eq
      have hc : c = 0 := (img1_startsWith2_left (v := []) hL1.has2).mp
        (hL1.fact h02 ⟨0 :: r.reverse, [], by simp [List.append_assoc]⟩)
      subst hc
      exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h01) ⟨r.reverse, rfl⟩
  · -- d1: ¬(1v0 ∧ 1v2)
    rintro v ⟨h10, h12⟩
    rcases img1_of_not_startsWith2 (hL1.drop_both h12)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h12)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h12 with ⟨h0, _⟩ | ⟨u', rfl, h1u2⟩
    · exact absurd h0 (by decide)
    · have h1u0 : L (1 :: u' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 1 (u' ++ [0])).mp h10 with h | h
        · exact hL.drop_right (w := 1 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 1 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
      exact hF.d1 u' ⟨h1u0, h1u2⟩
  · -- c6: ¬(0v1 ∧ 1v2)
    rintro v ⟨h01, h12⟩
    rcases img1_of_not_startsWith2 (hL1.drop_both h12)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h12)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h12 with ⟨h0, _⟩ | ⟨u', rfl, _⟩
    · exact absurd h0 (by decide)
    · exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h01)
        ⟨subst1 u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
  · -- c6s: ¬(1v0 ∧ 2v2)
    rintro v ⟨h10, h22⟩
    rcases img1_of_not_startsWith2 (hL1.drop_both h22)
      (img1_not_starts2_of_2 hL (hL1.drop_right (w := 2 :: v) h22)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h22 with ⟨h0, _⟩ | ⟨u', rfl, h2u2⟩
    · exact absurd h0 (by decide)
    · have h1u0 : L (1 :: u' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 1 (u' ++ [0])).mp h10 with h | h
        · exact hL.drop_right (w := 1 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 1 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
      exact hF.c6s u' ⟨h1u0, h2u2⟩
  · -- c7: 0v0 → 0v2 → (1v ∨ 2v) → 1v0 ∨ 2v0
    intro v h00 h02 h12
    have hnot2 : ¬ ∃ t, v = 2 :: t := by
      rcases h12 with h | h
      · exact img1_not_starts2_of_1 hL h
      · exact img1_not_starts2_of_2 hL h
    rcases img1_of_not_startsWith2 (hL1.drop_both h00) hnot2 with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h02 with ⟨_, rfl⟩ | ⟨u', rfl, h0u2⟩
    · -- v = []
      rcases hL.left_ext hL.has0 with ⟨a, ha⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · rcases hF.c7 [] ha hL.has02 (Or.inl hL.has1) with h10 | h20
        · exact Or.inl ((img1_a_subst1_0 hL 1 []).mpr (Or.inl h10))
        · exact Or.inr ((img1_a_subst1_0 hL 2 []).mpr (Or.inl h20))
      · exact Or.inl ((img1_a_subst1_0 hL 1 []).mpr (Or.inl ha))
      · exact Or.inr ((img1_a_subst1_0 hL 2 []).mpr (Or.inl ha))
    · have h0u0 : L (0 :: u' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 0 (u' ++ [0])).mp h00 with h | h
        · exact hL.drop_right (w := 0 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 0 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
      have h12u : L (1 :: u') ∨ L (2 :: u') := by
        rcases h12 with h | h
        · rcases (img1_a_subst1_0 hL 1 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using h) with ha | ha
          · exact Or.inl (hL.drop_right (w := 1 :: u') ha)
          · exact Or.inl (hL.drop_right (w := 1 :: u') ha)
        · rcases (img1_a_subst1_0 hL 2 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using h) with ha | ha
          · exact Or.inr (hL.drop_right (w := 2 :: u') ha)
          · exact Or.inr (hL.drop_right (w := 2 :: u') ha)
      rcases hF.c7 u' h0u0 h0u2 h12u with h1u0 | h2u0
      · rcases hL.right_ext h1u0 with ⟨b, hb⟩
        rcases fin3_cases b with rfl | rfl | rfl
        · exact Or.inl ((img1_a_subst1_0 hL 1 (u' ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb)))
        · exact absurd (hL.fact hb ⟨1 :: u', [], by simp [List.append_assoc]⟩) hF.c0
        · exact Or.inl ((img1_a_subst1_0 hL 1 (u' ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb)))
      · rcases hL.right_ext h2u0 with ⟨b, hb⟩
        rcases fin3_cases b with rfl | rfl | rfl
        · exact Or.inr ((img1_a_subst1_0 hL 2 (u' ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb)))
        · exact absurd (hL.fact hb ⟨2 :: u', [], by simp [List.append_assoc]⟩) hF.c0
        · exact Or.inr ((img1_a_subst1_0 hL 2 (u' ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb)))
  · -- c7p: vacuous since 1v2 forces v ends in 0, contradicting 1v1
    intro v h11 h12 _
    rcases img1_of_not_startsWith2 (hL1.drop_both h12)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h12)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h12 with ⟨h0, _⟩ | ⟨u', rfl, _⟩
    · exact absurd h0 (by decide)
    · exact absurd ⟨subst1 u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
        (img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h11))
  · -- e1: 0v2 → 2v0 → 0v0 ∨ 1v2
    intro v h02 h20
    rcases img1_of_not_startsWith2 (hL1.drop_both h20)
      (img1_not_starts2_of_2 hL (hL1.drop_right (w := 2 :: v) h20)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h02 with ⟨_, rfl⟩ | ⟨u', rfl, h0u2⟩
    · exact Or.inl (img1_has_00 hL)
    · have h2u0 : L (2 :: u' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 2 (u' ++ [0])).mp h20 with h | h
        · exact hL.drop_right (w := 2 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 2 :: u' ++ [0]) (by simpa [List.append_assoc] using h)
      rcases hF.e1 u' h0u2 h2u0 with h0u0 | h1u2
      · rcases hL.right_ext h0u0 with ⟨b, hb⟩
        rcases fin3_cases b with rfl | rfl | rfl
        · exact Or.inl ((img1_a_subst1_0 hL 0 (u' ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb)))
        · exact absurd (hL.fact hb ⟨0 :: u', [], by simp [List.append_assoc]⟩) hF.c0
        · exact Or.inl ((img1_a_subst1_0 hL 0 (u' ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb)))
      · exact Or.inr (by
          have heq : 1 :: subst1 (u' ++ [0]) ++ [2] = 1 :: (subst1 u' ++ [0]) ++ [2] := by
            simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
          rw [heq, img1_a_subst1_0_2 hL]; exact h1u2)
  · -- e1p: vacuous since 12, 22 ∉ img1 L
    intro v _ h12
    rcases h12 with h | h
    · exact absurd (hL1.fact h ⟨[], v ++ [1], by simp⟩) (img1_no_12 hL)
    · exact absurd (hL1.fact h ⟨[], v ++ [1], by simp⟩) (img1_no_22 hL)
  · -- e2: 0v2 → 1v0 → 1v1 → 0v0
    intro v h02 h10 h11
    rcases img1_of_not_startsWith2 (hL1.drop_both h10)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h10)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h02 with ⟨_, rfl⟩ | ⟨u', rfl, _⟩
    · exact img1_has_00 hL
    · exact absurd ⟨subst1 u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
        (img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left h11))
  · -- e2p: vacuous since 1v2 forces v ends in 0, contradicting 02v1
    intro v h12 _ h021
    rcases img1_of_not_startsWith2 (hL1.drop_both h12)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) h12)) with ⟨u, rfl⟩
    rcases img1_a_subst1_2_cases hL h12 with ⟨h0, _⟩ | ⟨u', rfl, _⟩
    · exact absurd h0 (by decide)
    · exact absurd ⟨subst1 u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
        (img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left (hL1.drop_left h021)))

/-! ### Local bipartite graph predicates and finite `decide` consequences of `Forb` -/

def N12 (L : Word → Prop) (u : Word) : Prop :=
  L (1 :: u) ∧ L (2 :: u) ∧ ∀ b : Letter, ¬ (L (1 :: u ++ [b]) ∧ L (2 :: u ++ [b]))

def N0 (L : Word → Prop) (u : Word) : Prop :=
  L (0 :: u) ∧ (L (1 :: u) ∨ L (2 :: u)) ∧
    ∀ b : Letter, ¬ (L (0 :: u ++ [b]) ∧ (L (1 :: u ++ [b]) ∨ L (2 :: u ++ [b])))

def N0_02 (L : Word → Prop) (u : Word) : Prop :=
  (L (0 :: u ++ [0]) ∨ L (0 :: u ++ [2])) ∧
    (L (1 :: u ++ [0]) ∨ L (1 :: u ++ [2]) ∨ L (2 :: u ++ [0]) ∨ L (2 :: u ++ [2])) ∧
    ¬ (L (0 :: u ++ [0]) ∧ (L (1 :: u ++ [0]) ∨ L (2 :: u ++ [0]))) ∧
    ¬ (L (0 :: u ++ [2]) ∧ (L (1 :: u ++ [2]) ∨ L (2 :: u ++ [2])))

def N0S1 (L : Word → Prop) (u : Word) : Prop :=
  L (0 :: u) ∧ (L (1 :: u) ∨ L (2 :: u)) ∧
    ((L (0 :: u ++ [1]) ∧ ¬ L (0 :: u ++ [0]) ∧ ¬ L (0 :: u ++ [2]) ∧
        ¬ L (1 :: u ++ [1]) ∧ ¬ L (2 :: u ++ [1])) ∨
     (¬ L (0 :: u ++ [1]) ∧ (L (1 :: u ++ [1]) ∨ L (2 :: u ++ [1])) ∧
        ¬ L (1 :: u ++ [0]) ∧ ¬ L (1 :: u ++ [2]) ∧ ¬ L (2 :: u ++ [0]) ∧ ¬ L (2 :: u ++ [2])))

def B0210 (L : Word → Prop) (u : Word) : Prop :=
  L (0 :: u ++ [2]) ∧ L (1 :: u ++ [0]) ∧ ¬ L (0 :: u ++ [0]) ∧ ¬ L (1 :: u ++ [2]) ∧
    ¬ L (2 :: u ++ [0]) ∧ ¬ L (2 :: u ++ [2])

def b2n (b : Bool) : ℕ := if b then 1 else 0
def b2i (b : Bool) : ℤ := if b then 1 else 0

def localOkB (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Bool :=
  let l0 := b00 || b01 || b02
  let l1 := b10 || b11 || b12
  let l2 := b20 || b21 || b22
  (l0 || l1 || l2) &&
  !(b01 && l2) &&
  !(b00 && (b12 || b22)) &&
  !(b11 && b22) &&
  !(b01 && b02) &&
  !(b10 && b12) &&
  !(b01 && b12) &&
  !(b10 && b22) &&
  (!(b00 && b02 && (l1 || l2)) || (b10 || b20)) &&
  (!(b11 && b12 && l2) || b21) &&
  (!(b02 && b20) || (b00 || b12)) &&
  (!(b02 && b10 && b11) || b00)

def localMB (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : ℤ :=
  let l0 := b00 || b01 || b02
  let l1 := b10 || b11 || b12
  let l2 := b20 || b21 || b22
  let r0 := b00 || b10 || b20
  let r1 := b01 || b11 || b21
  let r2 := b02 || b12 || b22
  (b2i b00 + b2i b01 + b2i b02 + b2i b10 + b2i b11 + b2i b12 + b2i b20 + b2i b21 + b2i b22) -
    (b2i l0 + b2i l1 + b2i l2) - (b2i r0 + b2i r1 + b2i r2) + 1

def localF0B (_b00 _b01 _b02 b10 b11 b12 b20 b21 b22 : Bool) : ℤ :=
  let l1 := b10 || b11 || b12
  let l2 := b20 || b21 || b22
  if l1 && l2 then (b2i (b10 && b20) + b2i (b11 && b21) + b2i (b12 && b22)) - 1 else 0

def localF1B (b00 _b01 b02 b10 _b11 b12 b20 _b21 b22 : Bool) : ℤ :=
  let r0 := b00 || b10 || b20
  let r2 := b02 || b12 || b22
  if r0 && r2 then (b2i (b00 && b02) + b2i (b10 && b12) + b2i (b20 && b22)) - 1 else 0

lemma bool_not_true_iff (b : Bool) : (!b) = true ↔ ¬ (b = true) := by
  cases b <;> decide

lemma local_truth_table :
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      localOkB b00 b01 b02 b10 b11 b12 b20 b21 b22 = true →
      (localF0B b00 b01 b02 b10 b11 b12 b20 b21 b22 < 0 →
        localMB b00 b01 b02 b10 b11 b12 b20 b21 b22 ≤ -1 ∧
        localF0B b00 b01 b02 b10 b11 b12 b20 b21 b22 = -1) ∧
      (localF1B b00 b01 b02 b10 b11 b12 b20 b21 b22 ≤ 0) ∧
      (localF1B b00 b01 b02 b10 b11 b12 b20 b21 b22 < 0 →
        localF1B b00 b01 b02 b10 b11 b12 b20 b21 b22 = -1) ∧
      (localMB b00 b01 b02 b10 b11 b12 b20 b21 b22 > 0 → b10 = true ∧ b11 = true) ∧
      (localF1B b00 b01 b02 b10 b11 b12 b20 b21 b22 < 0 →
        (localMB b00 b01 b02 b10 b11 b12 b20 b21 b22 ≤ -1 ∧
          (((b10 || b11 || b12) && (b20 || b21 || b22) &&
              !(b10 && b20) && !(b11 && b21) && !(b12 && b22)) = true ∨
           (b02 && b10 && !b00 && !b12 && !b20 && !b22) = true)) ∨
        (localMB b00 b01 b02 b10 b11 b12 b20 b21 b22 = 0 ∧
          b11 = true ∧ b12 = true ∧ b22 = false ∧
          (b00 || b10 || b20) = true ∧ (b01 || b11 || b21) = true ∧ (b02 || b12 || b22) = true)) ∧
      ((b00 || b02) = true ∧ (b10 || b12 || b20 || b22) = true ∧
        !(b00 && (b10 || b20)) = true ∧ !(b02 && (b12 || b22)) = true →
        !(b01 && (b11 || b21)) = true) ∧
      (!(((b00 || b01 || b02) && (b10 || b11 || b12 || b20 || b21 || b22)) &&
         ((b01 && !b00 && !b02 && !b11 && !b21) ||
          (!b01 && (b11 || b21) && !b10 && !b12 && !b20 && !b22)) &&
         (b00 || b10 || b20) && (b02 || b12 || b22)) = true) := by
  decide

lemma Basic.mem_left_iff_exists_B {L : Word → Prop} (hL : Basic L) (w : Word) (a : Letter) :
    L (a :: w) ↔ L (a :: w ++ [0]) ∨ L (a :: w ++ [1]) ∨ L (a :: w ++ [2]) := by
  constructor
  · intro h
    rcases hL.right_ext h with ⟨b, hb⟩
    rcases fin3_cases b with rfl | rfl | rfl
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  · rintro (h | h | h)
    · exact hL.drop_right (w := a :: w) h
    · exact hL.drop_right (w := a :: w) h
    · exact hL.drop_right (w := a :: w) h

lemma Basic.mem_right_iff_exists_B {L : Word → Prop} (hL : Basic L) (w : Word) (b : Letter) :
    L (w ++ [b]) ↔ L (0 :: w ++ [b]) ∨ L (1 :: w ++ [b]) ∨ L (2 :: w ++ [b]) := by
  constructor
  · intro h
    rcases hL.left_ext h with ⟨a, ha⟩
    rcases fin3_cases a with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  · rintro (h | h | h)
    · exact hL.drop_left h
    · exact hL.drop_left h
    · exact hL.drop_left h

lemma local_bridge {L : Word → Prop} (hL : Basic L) (hF : Forb L) {w : Word} (hw : L w) :
    let b00 := @decide (L (0 :: w ++ [0])) (Classical.propDecidable _)
    let b01 := @decide (L (0 :: w ++ [1])) (Classical.propDecidable _)
    let b02 := @decide (L (0 :: w ++ [2])) (Classical.propDecidable _)
    let b10 := @decide (L (1 :: w ++ [0])) (Classical.propDecidable _)
    let b11 := @decide (L (1 :: w ++ [1])) (Classical.propDecidable _)
    let b12 := @decide (L (1 :: w ++ [2])) (Classical.propDecidable _)
    let b20 := @decide (L (2 :: w ++ [0])) (Classical.propDecidable _)
    let b21 := @decide (L (2 :: w ++ [1])) (Classical.propDecidable _)
    let b22 := @decide (L (2 :: w ++ [2])) (Classical.propDecidable _)
    localOkB b00 b01 b02 b10 b11 b12 b20 b21 b22 = true ∧
    mVal L w = localMB b00 b01 b02 b10 b11 b12 b20 b21 b22 ∧
    F0Val L w = localF0B b00 b01 b02 b10 b11 b12 b20 b21 b22 ∧
    F1Val L w = localF1B b00 b01 b02 b10 b11 b12 b20 b21 b22 := by
  classical
  dsimp only
  have hl0 : (decide (L (0 :: w ++ [0])) || decide (L (0 :: w ++ [1])) || decide (L (0 :: w ++ [2]))) =
      decide (L (0 :: w)) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_left_iff_exists_B w 0, or_assoc]
  have hl1 : (decide (L (1 :: w ++ [0])) || decide (L (1 :: w ++ [1])) || decide (L (1 :: w ++ [2]))) =
      decide (L (1 :: w)) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_left_iff_exists_B w 1, or_assoc]
  have hl2 : (decide (L (2 :: w ++ [0])) || decide (L (2 :: w ++ [1])) || decide (L (2 :: w ++ [2]))) =
      decide (L (2 :: w)) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_left_iff_exists_B w 2, or_assoc]
  have hr0 : (decide (L (0 :: w ++ [0])) || decide (L (1 :: w ++ [0])) || decide (L (2 :: w ++ [0]))) =
      decide (L (w ++ [0])) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_right_iff_exists_B w 0, or_assoc]
  have hr1 : (decide (L (0 :: w ++ [1])) || decide (L (1 :: w ++ [1])) || decide (L (2 :: w ++ [1]))) =
      decide (L (w ++ [1])) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_right_iff_exists_B w 1, or_assoc]
  have hr2 : (decide (L (0 :: w ++ [2])) || decide (L (1 :: w ++ [2])) || decide (L (2 :: w ++ [2]))) =
      decide (L (w ++ [2])) := by
    rw [Bool.eq_iff_iff]; simp [hL.mem_right_iff_exists_B w 2, or_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [localOkB, hl0, hl1, hl2, Bool.and_eq_true, Bool.or_eq_true, bool_not_true_iff,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases hL.left_ext hw with ⟨a, ha⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
    · exact hF.c1 w
    · exact hF.no00_12 w
    · exact hF.no11_22 w
    · exact hF.d0 w
    · exact hF.d1 w
    · exact hF.c6 w
    · exact hF.c6s w
    · by_cases h : (L (0 :: w ++ [0]) ∧ L (0 :: w ++ [2])) ∧ (L (1 :: w) ∨ L (2 :: w))
      · exact Or.inr (hF.c7 w h.1.1 h.1.2 h.2)
      · exact Or.inl h
    · by_cases h : (L (1 :: w ++ [1]) ∧ L (1 :: w ++ [2])) ∧ L (2 :: w)
      · exact Or.inr (hF.c7p w h.1.1 h.1.2 h.2)
      · exact Or.inl h
    · by_cases h : L (0 :: w ++ [2]) ∧ L (2 :: w ++ [0])
      · exact Or.inr (hF.e1 w h.1 h.2)
      · exact Or.inl h
    · by_cases h : (L (0 :: w ++ [2]) ∧ L (1 :: w ++ [0])) ∧ L (1 :: w ++ [1])
      · exact Or.inr (hF.e2 w h.1.1 h.1.2 h.2)
      · exact Or.inl h
  · have hB : (Bset L w).card =
        (Rset L (0 :: w)).card + (Rset L (1 :: w)).card + (Rset L (2 :: w)).card :=
      card_Bset_eq_sum_Rset_three hL w
    have hR0 : (Rset L (0 :: w)).card =
        (if L (0 :: w ++ [0]) then 1 else 0) + (if L (0 :: w ++ [1]) then 1 else 0) +
          (if L (0 :: w ++ [2]) then 1 else 0) := card_filter_fin3 _
    have hR1 : (Rset L (1 :: w)).card =
        (if L (1 :: w ++ [0]) then 1 else 0) + (if L (1 :: w ++ [1]) then 1 else 0) +
          (if L (1 :: w ++ [2]) then 1 else 0) := card_filter_fin3 _
    have hR2 : (Rset L (2 :: w)).card =
        (if L (2 :: w ++ [0]) then 1 else 0) + (if L (2 :: w ++ [1]) then 1 else 0) +
          (if L (2 :: w ++ [2]) then 1 else 0) := card_filter_fin3 _
    have hLc : (Lset L w).card =
        (if L (0 :: w) then 1 else 0) + (if L (1 :: w) then 1 else 0) +
          (if L (2 :: w) then 1 else 0) := card_filter_fin3 _
    have hRc : (Rset L w).card =
        (if L (w ++ [0]) then 1 else 0) + (if L (w ++ [1]) then 1 else 0) +
          (if L (w ++ [2]) then 1 else 0) := card_filter_fin3 _
    simp only [localMB, hl0, hl1, hl2, hr0, hr1, hr2, b2i, decide_eq_true_eq, mVal, hw, ↓reduceIte,
      hB, hR0, hR1, hR2, hLc, hRc]
    push_cast; ring
  · have hI : (Rset L (1 :: w) ∩ Rset L (2 :: w)).card =
        (if L (1 :: w ++ [0]) ∧ L (2 :: w ++ [0]) then 1 else 0) +
        (if L (1 :: w ++ [1]) ∧ L (2 :: w ++ [1]) then 1 else 0) +
        (if L (1 :: w ++ [2]) ∧ L (2 :: w ++ [2]) then 1 else 0) := by
      have : Rset L (1 :: w) ∩ Rset L (2 :: w) =
          Finset.univ.filter fun b => L (1 :: w ++ [b]) ∧ L (2 :: w ++ [b]) := by
        ext b; simp [Rset]
      rw [this, card_filter_fin3]
    simp only [localF0B, hl1, hl2, Bool.and_eq_true, decide_eq_true_eq, b2i, F0Val, hI]
    by_cases h : L (1 :: w) ∧ L (2 :: w) <;> simp [h]
  · have hI : (Lset L (w ++ [0]) ∩ Lset L (w ++ [2])).card =
        (if L (0 :: w ++ [0]) ∧ L (0 :: w ++ [2]) then 1 else 0) +
        (if L (1 :: w ++ [0]) ∧ L (1 :: w ++ [2]) then 1 else 0) +
        (if L (2 :: w ++ [0]) ∧ L (2 :: w ++ [2]) then 1 else 0) := by
      have : Lset L (w ++ [0]) ∩ Lset L (w ++ [2]) =
          Finset.univ.filter fun a => L (a :: w ++ [0]) ∧ L (a :: w ++ [2]) := by
        ext a; simp [Lset]
      rw [this, card_filter_fin3]
    simp only [localF1B, hr0, hr2, Bool.and_eq_true, decide_eq_true_eq, b2i, F1Val, hI]
    by_cases h : L (w ++ [0]) ∧ L (w ++ [2]) <;> simp [h]

lemma Forb.F0_neg_m_neg {L : Word → Prop} (hL : Basic L) (hF : Forb L) {w : Word}
    (hf : F0Val L w < 0) : mVal L w ≤ -1 ∧ F0Val L w = -1 := by
  have hw : L w := by
    by_contra hnw
    have h1 : ¬ L (1 :: w) := fun h => hnw (hL.drop_left h)
    simp [F0Val, h1] at hf
  rcases local_bridge hL hF hw with ⟨hok, hm, hf0, _⟩
  rw [hf0] at hf
  rw [hm, hf0]
  exact (local_truth_table _ _ _ _ _ _ _ _ _ hok).1 hf

lemma Forb.F1_le_zero {L : Word → Prop} (hL : Basic L) (hF : Forb L) (w : Word) :
    F1Val L w ≤ 0 := by
  by_cases hw : L w
  · rcases local_bridge hL hF hw with ⟨hok, _, _, hf1⟩
    rw [hf1]
    exact (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.1
  · have h0 : ¬ L (w ++ [0]) := fun h => hw (hL.drop_right h)
    simp [F1Val, h0]

lemma Forb.F1_neg_eq_neg_one {L : Word → Prop} (hL : Basic L) (hF : Forb L) {w : Word}
    (hf : F1Val L w < 0) : F1Val L w = -1 := by
  have hw : L w := by
    by_contra hnw
    have h0 : ¬ L (w ++ [0]) := fun h => hnw (hL.drop_right h)
    simp [F1Val, h0] at hf
  rcases local_bridge hL hF hw with ⟨hok, _, _, hf1⟩
  rw [hf1] at hf ⊢
  exact (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.2.1 hf

lemma Forb.m_pos_1p0_1p1 {L : Word → Prop} (hL : Basic L) (hF : Forb L) {p : Word}
    (hm : mVal L p > 0) : L (1 :: p ++ [0]) ∧ L (1 :: p ++ [1]) := by
  have hp : L p := by
    by_contra hnp; simp [mVal, hnp] at hm
  rcases local_bridge hL hF hp with ⟨hok, hm', _, _⟩
  rw [hm'] at hm
  have hres := (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.2.2.1 hm
  simpa only [decide_eq_true_eq] using hres

lemma Forb.F1_neg_dichotomy {L : Word → Prop} (hL : Basic L) (hF : Forb L) {u : Word}
    (hf : F1Val L u < 0) :
    (mVal L u ≤ -1 ∧ (N12 L u ∨ B0210 L u)) ∨
    (mVal L u = 0 ∧ L (1 :: u ++ [1]) ∧ L (1 :: u ++ [2]) ∧ ¬ L (2 :: u ++ [2]) ∧
      L (u ++ [0]) ∧ L (u ++ [1]) ∧ L (u ++ [2])) := by
  have hu : L u := by
    by_contra hnu
    have h0 : ¬ L (u ++ [0]) := fun h => hnu (hL.drop_right h)
    simp [F1Val, h0] at hf
  rcases local_bridge hL hF hu with ⟨hok, hm, _, hf1⟩
  rw [hf1] at hf
  rw [hm]
  have hres := (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.2.2.2.1 hf
  rcases hres with ⟨hml, hn12 | hb02⟩ | ⟨hm0, h11, h12, h22, hr0, hr1, hr2⟩
  · left; refine ⟨hml, Or.inl ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, bool_not_true_iff, decide_eq_true_eq] at hn12
    refine ⟨(hL.mem_left_iff_exists_B u 1).mpr ?_,
      (hL.mem_left_iff_exists_B u 2).mpr ?_, fun b => ?_⟩
    · rcases hn12.1.1.1.1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hn12.1.1.1.2 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases fin3_cases b with rfl | rfl | rfl
      · exact hn12.1.1.2
      · exact hn12.1.2
      · exact hn12.2
  · left; refine ⟨hml, Or.inr ?_⟩
    simp only [Bool.and_eq_true, bool_not_true_iff, decide_eq_true_eq] at hb02
    exact ⟨hb02.1.1.1.1.1, hb02.1.1.1.1.2, hb02.1.1.1.2, hb02.1.1.2, hb02.1.2, hb02.2⟩
  · right
    simp only [Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h12 h22 hr0 hr1 hr2
    refine ⟨hm0, h11, h12, h22,
      (hL.mem_right_iff_exists_B u 0).mpr ?_,
      (hL.mem_right_iff_exists_B u 1).mpr ?_,
      (hL.mem_right_iff_exists_B u 2).mpr ?_⟩
    · rcases hr0 with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases hr1 with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases hr2 with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)

lemma Forb.N0_02_imp_N0 {L : Word → Prop} (hL : Basic L) (hF : Forb L) {u : Word}
    (h : N0_02 L u) : N0 L u := by
  rcases h with ⟨h0, h12, hdisj0, hdisj2⟩
  have h0u : L (0 :: u) := by
    rcases h0 with ha | ha <;> exact hL.drop_right (w := 0 :: u) ha
  have hu : L u := hL.drop_left h0u
  have h12u : L (1 :: u) ∨ L (2 :: u) := by
    rcases h12 with ha | ha | ha | ha
    · exact Or.inl (hL.drop_right (w := 1 :: u) ha)
    · exact Or.inl (hL.drop_right (w := 1 :: u) ha)
    · exact Or.inr (hL.drop_right (w := 2 :: u) ha)
    · exact Or.inr (hL.drop_right (w := 2 :: u) ha)
  rcases local_bridge hL hF hu with ⟨hok, _, _, _⟩
  have htab := (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.2.2.2.2.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, bool_not_true_iff, decide_eq_true_eq] at htab
  have h1 : ¬ (L (0 :: u ++ [1]) ∧ (L (1 :: u ++ [1]) ∨ L (2 :: u ++ [1]))) :=
    htab ⟨h0, (by rcases h12 with a | a | a | a
                  · exact Or.inl (Or.inl (Or.inl a))
                  · exact Or.inl (Or.inl (Or.inr a))
                  · exact Or.inl (Or.inr a)
                  · exact Or.inr a), hdisj0, hdisj2⟩
  refine ⟨h0u, h12u, fun b => ?_⟩
  rcases fin3_cases b with rfl | rfl | rfl
  · exact hdisj0
  · exact h1
  · exact hdisj2

lemma Forb.N0S1_and_p02_false {L : Word → Prop} (hL : Basic L) (hF : Forb L) {u : Word}
    (hn : N0S1 L u) (h0 : L (u ++ [0])) (h2 : L (u ++ [2])) : False := by
  have hu : L u := hL.drop_right h0
  rcases local_bridge hL hF hu with ⟨hok, _, _, _⟩
  have htab := (local_truth_table _ _ _ _ _ _ _ _ _ hok).2.2.2.2.2.2
  simp only [bool_not_true_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htab
  apply htab
  have hl0 := (hL.mem_left_iff_exists_B u 0).mp hn.1
  have hr0 := (hL.mem_right_iff_exists_B u 0).mp h0
  have hr2 := (hL.mem_right_iff_exists_B u 2).mp h2
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases hl0 with a | a | a; exact Or.inl (Or.inl a); exact Or.inl (Or.inr a); exact Or.inr a
  · rcases hn.2.1 with h1 | h2'
    · rcases (hL.mem_left_iff_exists_B u 1).mp h1 with a | a | a
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr a))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr a)))
    · rcases (hL.mem_left_iff_exists_B u 2).mp h2' with a | a | a
      · exact Or.inl (Or.inl (Or.inr a))
      · exact Or.inl (Or.inr a)
      · exact Or.inr a
  · rcases hn.2.2 with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
    · exact Or.inl ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
    · exact Or.inr ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
  · rcases hr0 with a | a | a; exact Or.inl (Or.inl a); exact Or.inl (Or.inr a); exact Or.inr a
  · rcases hr2 with a | a | a; exact Or.inl (Or.inl a); exact Or.inl (Or.inr a); exact Or.inr a

lemma F0Val_neg_imp_N12 {L : Word → Prop} {u : Word} (hf : F0Val L u < 0) :
    N12 L u := by
  classical
  by_cases h12 : L (1 :: u) ∧ L (2 :: u)
  · simp only [F0Val, h12] at hf
    have hcard : (Rset L (1 :: u) ∩ Rset L (2 :: u)).card = 0 := by omega
    have hempty := Finset.card_eq_zero.mp hcard
    refine ⟨h12.1, h12.2, fun b hb => ?_⟩
    have : b ∈ Rset L (1 :: u) ∩ Rset L (2 :: u) := by
      simp only [Finset.mem_inter, Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb.1, hb.2⟩
    rw [hempty] at this
    exact Finset.notMem_empty b this
  · simp [F0Val, h12] at hf

/-! ### Structural invariants (`Struct`: Z1, Z0, M1, M0, S1_1, S1_0) -/

def B0210Dual (L : Word → Prop) (u : Word) : Prop :=
  L (1 :: u ++ [2]) ∧ L (0 :: 2 :: u ++ [1]) ∧ ¬ L (1 :: u ++ [1]) ∧ ¬ L (0 :: 2 :: u ++ [2]) ∧
    ¬ L (1 :: 2 :: u ++ [1]) ∧ ¬ L (2 :: 2 :: u ++ [1]) ∧
    ¬ L (1 :: 2 :: u ++ [2]) ∧ ¬ L (2 :: 2 :: u ++ [2])

structure Struct (L : Word → Prop) : Prop where
  Z1 : ∀ p, L (p ++ [0]) → L (p ++ [2]) → cnt 1 p = 0
  Z0 : ∀ p, L (p ++ [1]) → L (p ++ [2]) → cnt 0 p = 0
  M1 : ∀ k p, L (1 :: List.replicate k 2 ++ [1]) → L (1 :: List.replicate k 2 ++ [2]) →
    L (1 :: p ++ [0]) → L (1 :: p ++ [1]) → k + 1 ≤ cnt 2 p
  M0 : ∀ k p, L (0 :: List.replicate k 2 ++ [0]) → L (0 :: List.replicate k 2 ++ [2]) →
    L (0 :: p ++ [0]) → L (0 :: p ++ [1]) → k + 1 ≤ cnt 2 p
  S1_1 : ∀ u p, B0210 L u → L (1 :: p ++ [1]) → (L (1 :: p ++ [0]) ∨ L (1 :: p ++ [2])) → False
  S1_0 : ∀ u p, B0210Dual L u → L (0 :: p ++ [0]) → (L (0 :: p ++ [1]) ∨ L (0 :: p ++ [2])) → False

lemma cnt2_pos_of_0_p_1 {L : Word → Prop} (hL : Basic L) (hc0 : ¬ L [0, 1]) {p : Word}
    (h : L (0 :: p ++ [1])) : 1 ≤ cnt 2 p := by
  by_contra hlt
  have h2 : cnt 2 p = 0 := by omega
  have hno2 : ∀ c ∈ p, c ≠ 2 := by
    intro c hc hce
    subst hce
    have : 0 < p.count 2 := List.count_pos_iff.mpr hc
    change 0 < cnt 2 p at this
    omega
  -- Induct on p: a word of 0s and 1s with 0 :: p ++ [1] contains [0, 1]
  have aux : ∀ w : Word, (∀ c ∈ w, c ≠ 2) → [0, 1] <:+: 0 :: w ++ [1] := by
    intro w
    induction w with
    | nil => intro _; exact ⟨[], [], rfl⟩
    | cons a t ih =>
      intro hmem
      rcases fin3_cases a with rfl | rfl | rfl
      · have hih := ih (fun c hc => hmem c (List.mem_cons_of_mem _ hc))
        exact hih.trans ⟨[0], [], by simp⟩
      · exact ⟨[], t ++ [1], by simp⟩
      · exact absurd rfl (hmem 2 (List.mem_cons_self ..))
  exact hc0 (hL.fact h (aux p hno2))

lemma subst0_replicate_two (k : ℕ) : subst0 (List.replicate k 2) = List.replicate k 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, subst0_cons, S0_val2, ih]

lemma Struct.R3_eq_replicate {L : Word → Prop} (hS : Struct L) {w : Word}
    (h0 : L (w ++ [0])) (h1 : L (w ++ [1])) (h2 : L (w ++ [2])) :
    w = List.replicate w.length 2 := by
  have hz1 : cnt 1 w = 0 := hS.Z1 w h0 h2
  have hz0 : cnt 0 w = 0 := hS.Z0 w h1 h2
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun c hc => ?_⟩
  rcases fin3_cases c with rfl | rfl | rfl
  · have : 0 < cnt 0 w := List.count_pos_iff.mpr hc; omega
  · have : 0 < cnt 1 w := List.count_pos_iff.mpr hc; omega
  · rfl

lemma Struct_img0 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hS : Struct L) :
    Struct (img0 L) := by
  have hL0 := img0_basic hL
  refine { Z1 := ?_, Z0 := ?_, M1 := ?_, M0 := ?_, S1_1 := ?_, S1_0 := ?_ }
  · -- Z1: q0, q2 ∈ img0 L → cnt 1 q = 0
    intro q h0 h2
    rcases img0_of_not_endsWith0 (hL0.drop_right h0) (img0_not_ends0_of_0 hL h0) with ⟨p, rfl⟩
    have h0' : img0 L (subst0 (p ++ [1])) := (img0_subst0_right_letter p 1).mp h0
    have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp h2
    rw [img0_subst0_iff hL] at h0' h2'
    have hp := parikh_subst0 p
    simp only [parikh, M0, Prod.mk.injEq] at hp
    cases p with
    | nil => simp [subst0_nil, cnt_nil]
    | cons a p' =>
      rcases fin3_cases a with rfl | rfl | rfl
      · have hz := hS.Z0 (0 :: p') h0' h2'; omega
      · have hz := hS.Z0 (1 :: p') h0' h2'; omega
      · have hp1 : L (p' ++ [1]) := by
          rcases h0' with h | h <;> exact hL.drop_left h
        have hp2 : L (p' ++ [2]) := by
          rcases h2' with h | h <;> exact hL.drop_left h
        have hz := hS.Z0 p' hp1 hp2
        simp [cnt_cons] at hp
        omega
  · -- Z0: q1, q2 ∈ img0 L → cnt 0 q = 0
    intro q h1 h2
    rcases img0_of_not_endsWith0 (hL0.drop_right h1) (img0_not_ends0_of_1 hL h1) with ⟨p, rfl⟩
    have h1' : img0 L (subst0 (p ++ [0])) := (img0_subst0_right_letter p 0).mp h1
    have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp h2
    rw [img0_subst0_iff hL] at h1' h2'
    have hp := parikh_subst0 p
    simp only [parikh, M0, Prod.mk.injEq] at hp
    cases p with
    | nil => simp [subst0_nil, cnt_nil]
    | cons a p' =>
      rcases fin3_cases a with rfl | rfl | rfl
      · have hz := hS.Z1 (0 :: p') h1' h2'; omega
      · have hz := hS.Z1 (1 :: p') h1' h2'; omega
      · have hp0 : L (p' ++ [0]) := by
          rcases h1' with h | h <;> exact hL.drop_left h
        have hp2 : L (p' ++ [2]) := by
          rcases h2' with h | h <;> exact hL.drop_left h
        have hz := hS.Z1 p' hp0 hp2
        simp [cnt_cons] at hp
        omega
  · -- M1
    intro k q h1k1 h1k2 h1q0 h1q1
    rcases img0_of_not_endsWith0 (hL0.drop_both h1q0) (img0_not_ends0_of_0 hL (hL0.drop_left h1q0)) with ⟨p, rfl⟩
    have h0k0 : L (0 :: List.replicate k 2 ++ [0]) :=
      (img0_subst0_1_c hL (List.replicate k 2) 0).mp (by simpa [subst0_replicate_two, phi0_0] using h1k1)
    have h0k2 : L (0 :: List.replicate k 2 ++ [2]) :=
      (img0_subst0_1_c hL (List.replicate k 2) 2).mp (by simpa [subst0_replicate_two, phi0_2] using h1k2)
    have h0p1 : L (0 :: p ++ [1]) := (img0_subst0_1_c hL p 1).mp h1q0
    have h0p0 : L (0 :: p ++ [0]) := (img0_subst0_1_c hL p 0).mp h1q1
    have hle := hS.M0 k p h0k0 h0k2 h0p0 h0p1
    have hp := parikh_subst0 p
    simp only [parikh, M0, Prod.mk.injEq] at hp
    omega
  · -- M0
    intro k q h0k0 h0k2 h0q0 h0q1
    cases k with
    | zero => exact cnt2_pos_of_0_p_1 hL0 (img0_no_01 hL) h0q1
    | succ k' =>
      rcases img0_of_not_endsWith0 (hL0.drop_both h0q0) (img0_not_ends0_of_0 hL (hL0.drop_left h0q0)) with ⟨u, rfl⟩
      rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) h0q0) with rfl | ⟨p, rfl, _⟩
      · exact absurd h0q0 (img0_no_00 hL)
      · have h1k1 : L (1 :: List.replicate k' 2 ++ [1]) :=
          (img0_subst0_02_c hL (List.replicate k' 2) 1).mp
            (by simpa [List.replicate_succ, subst0_replicate_two, phi0_1] using h0k0)
        have h1k2 : L (1 :: List.replicate k' 2 ++ [2]) :=
          (img0_subst0_02_c hL (List.replicate k' 2) 2).mp
            (by simpa [List.replicate_succ, subst0_replicate_two, phi0_2] using h0k2)
        have h1p1 : L (1 :: p ++ [1]) := (img0_subst0_02_c hL p 1).mp h0q0
        have h1p0 : L (1 :: p ++ [0]) := (img0_subst0_02_c hL p 0).mp h0q1
        have hle := hS.M1 k' p h1k1 h1k2 h1p0 h1p1
        have hp := parikh_subst0 (2 :: p)
        simp only [parikh, M0, Prod.mk.injEq] at hp
        simp [cnt_cons] at hp
        omega
  · -- S1_1
    intro v q hb hq1 hq02
    rcases img0_of_not_endsWith0 (hL0.drop_both hb.2.1) (img0_not_ends0_of_0 hL (hL0.drop_left hb.2.1)) with ⟨u, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 u) hb.1) with rfl | ⟨u', rfl, _⟩
    · exact hF.c0 ((img0_subst0_1_c hL [] 1).mp hb.2.1)
    · rcases img0_of_not_endsWith0 (hL0.drop_both hq1) (img0_not_ends0_of_1 hL (hL0.drop_left hq1)) with ⟨p, rfl⟩
      have hp0 : L (0 :: p ++ [0]) := (img0_subst0_1_c hL p 0).mp hq1
      have hp12 : L (0 :: p ++ [1]) ∨ L (0 :: p ++ [2]) := by
        rcases hq02 with h0 | h2
        · exact Or.inl ((img0_subst0_1_c hL p 1).mp h0)
        · exact Or.inr ((img0_subst0_1_c hL p 2).mp h2)
      refine hS.S1_0 u' p ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hp0 hp12
      · exact (img0_subst0_02_c hL u' 2).mp hb.1
      · exact (img0_subst0_12_c hL u' 1).mp hb.2.1
      · intro h; exact hb.2.2.1 ((img0_subst0_02_c hL u' 1).mpr h)
      · intro h; exact hb.2.2.2.1 ((img0_subst0_12_c hL u' 2).mpr h)
      · intro h; exact hb.2.2.2.2.1 ((img0_subst0_22_c hL u' 1).mpr (Or.inl h))
      · intro h; exact hb.2.2.2.2.1 ((img0_subst0_22_c hL u' 1).mpr (Or.inr h))
      · intro h; exact hb.2.2.2.2.2 ((img0_subst0_22_c hL u' 2).mpr (Or.inl h))
      · intro h; exact hb.2.2.2.2.2 ((img0_subst0_22_c hL u' 2).mpr (Or.inr h))
  · -- S1_0
    intro v q hb hq0 hq12
    rcases img0_of_not_endsWith0 (hL0.drop_both (hL0.drop_left hb.2.1))
      (img0_not_ends0_of_1 hL (hL0.drop_left (hL0.drop_left hb.2.1))) with ⟨u, rfl⟩
    rcases img0_of_not_endsWith0 (hL0.drop_both hq0) (img0_not_ends0_of_0 hL (hL0.drop_left hq0)) with ⟨p0, rfl⟩
    rcases img0_0_subst0_cases hL (hL0.drop_right (w := 0 :: subst0 p0) hq0) with rfl | ⟨p, rfl, _⟩
    · exact img0_no_00 hL hq0
    · have hp1 : L (1 :: p ++ [1]) := (img0_subst0_02_c hL p 1).mp hq0
      have hp02 : L (1 :: p ++ [0]) ∨ L (1 :: p ++ [2]) := by
        rcases hq12 with h1 | h2
        · exact Or.inl ((img0_subst0_02_c hL p 0).mp h1)
        · exact Or.inr ((img0_subst0_02_c hL p 2).mp h2)
      refine hS.S1_1 u p ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hp1 hp02
      · exact (img0_subst0_1_c hL u 2).mp hb.1
      · exact (img0_subst0_02_c hL u 0).mp hb.2.1
      · intro h; exact hb.2.2.1 ((img0_subst0_1_c hL u 0).mpr h)
      · intro h; exact hb.2.2.2.1 ((img0_subst0_02_c hL u 2).mpr h)
      · intro h
        rcases hL.left_ext h with ⟨a, ha⟩
        rcases fin3_cases a with rfl | rfl | rfl
        · exact hb.2.2.2.2.1 ((img0_subst0_12_c hL u 0).mpr ha)
        · exact hb.2.2.2.2.2.1 ((img0_subst0_22_c hL u 0).mpr (Or.inl ha))
        · exact hb.2.2.2.2.2.1 ((img0_subst0_22_c hL u 0).mpr (Or.inr ha))
      · intro h
        rcases hL.left_ext h with ⟨a, ha⟩
        rcases fin3_cases a with rfl | rfl | rfl
        · exact hb.2.2.2.2.2.2.1 ((img0_subst0_12_c hL u 2).mpr ha)
        · exact hb.2.2.2.2.2.2.2 ((img0_subst0_22_c hL u 2).mpr (Or.inl ha))
        · exact hb.2.2.2.2.2.2.2 ((img0_subst0_22_c hL u 2).mpr (Or.inr ha))

lemma Struct_img1 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hS : Struct L) :
    Struct (img1 L) := by
  have hL1 := img1_basic hL
  refine { Z1 := ?_, Z0 := ?_, M1 := ?_, M0 := ?_, S1_1 := ?_, S1_0 := ?_ }
  · -- Z1: q0, q2 ∈ img1 L → cnt 1 q = 0
    intro q h0 h2
    by_cases hq : q = []
    · subst hq; rfl
    · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hq) with ⟨c, r, hcr⟩
      have hq_eq : q = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
      subst hq_eq
      have hc : c = 0 := (img1_startsWith2_left (v := []) hL1.has2).mp
        (hL1.fact h2 ⟨r.reverse, [], by simp [List.append_assoc]⟩)
      subst hc
      by_cases hst : ∃ t, r.reverse = 2 :: t
      · rcases hst with ⟨t, ht⟩
        rw [ht] at h0 h2 ⊢
        rcases img1_startsWith2_decomp.mp (hL1.drop_right h0) with ⟨u0, hu0, _⟩
        have ht0 : t ++ [0] = subst1 u0 := hu0
        cases u0 using List.reverseRecOn with
        | nil => simp [subst1_nil] at ht0
        | append_singleton u c =>
          rcases fin3_cases c with rfl | rfl | rfl
          · simp only [subst1_append, subst1_cons, S1_val0, subst1_nil, List.append_nil] at ht0
            have ht' : t = subst1 u := List.append_inj_left' ht0 rfl
            subst ht'
            have h0' : img1 L (2 :: subst1 (u ++ [0]) ++ [0]) := by
              simpa [subst1_append, subst1_cons, S1_val0, subst1_nil, List.append_assoc] using h0
            have h2' : img1 L (2 :: (subst1 u ++ [0]) ++ [2]) := by
              simpa [List.append_assoc] using h2
            have hp0 : L (2 :: u ++ [0]) := by
              rcases (img1_a_subst1_0 hL 2 (u ++ [0])).mp h0' with h | h
              · exact hL.drop_right (w := 2 :: u ++ [0]) (by simpa [List.append_assoc] using h)
              · exact hL.drop_right (w := 2 :: u ++ [0]) (by simpa [List.append_assoc] using h)
            have hp2 : L (2 :: u ++ [2]) := (img1_a_subst1_0_2 hL 2 u).mp h2'
            have hz := hS.Z1 (2 :: u) hp0 hp2
            have hp := parikh_subst1 u
            simp only [parikh, M1, Prod.mk.injEq] at hp
            simp [cnt_cons, cnt_append, cnt_nil] at hz ⊢
            omega
          · have := congrArg List.getLast? ht0; simp [subst1_append, subst1_cons, S1_val1, subst1_nil] at this
          · have := congrArg List.getLast? ht0; simp [subst1_append, subst1_cons, S1_val2, subst1_nil] at this
      · rcases img1_of_not_startsWith2 (hL1.drop_right (w := r.reverse) (hL1.drop_right h0)) hst with ⟨u, hu⟩
        rw [hu] at h0 h2 ⊢
        have h0' : L (u ++ [0]) := by
          have : img1 L (subst1 (u ++ [0]) ++ [0]) := by
            simpa [subst1_append, subst1_cons, S1_val0, subst1_nil, List.append_assoc] using h0
          rcases (img1_subst1_append0 hL (u ++ [0])).mp this with h | h
          · exact hL.drop_right (w := u ++ [0]) (by simpa [List.append_assoc] using h)
          · exact hL.drop_right (w := u ++ [0]) (by simpa [List.append_assoc] using h)
        have h2' : L (u ++ [2]) := by
          have : img1 L (subst1 (u ++ [2])) := by
            simpa [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc] using h2
          rw [img1_subst1_iff hL] at this; simpa using this
        have hz := hS.Z1 u h0' h2'
        have hp := parikh_subst1 u
        simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil]
        omega
  · -- Z0: q1, q2 ∈ img1 L → cnt 0 q = 0
    intro q h1 h2
    by_cases hq : q = []
    · subst hq; rfl
    · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hq) with ⟨c, r, hcr⟩
      have hq_eq : q = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
      subst hq_eq
      have hc : c = 0 := (img1_startsWith2_left (v := []) hL1.has2).mp
        (hL1.fact h2 ⟨r.reverse, [], by simp [List.append_assoc]⟩)
      subst hc
      exact absurd ⟨r.reverse, rfl⟩ (img1_not_ends0_of_1 hL hF.c0 h1)
  · -- M1: vacuous since 12 ∉ img1 L
    intro k p _ h1k2 _ _
    have h12 : img1 L [1, 2] := by
      cases k with
      | zero => exact h1k2
      | succ k' => exact hL1.fact h1k2 ⟨[], List.replicate k' 2 ++ [2], by simp [List.replicate_succ]⟩
    exact absurd h12 (img1_no_12 hL)
  · -- M0: k = 0 from 01 ∉ img1 L; k ≥ 1 vacuous since 22 ∉ img1 L
    intro k p _ h0k2 _ h0p1
    cases k with
    | zero => exact cnt2_pos_of_0_p_1 hL1 (img1_no_01 hL hF.c0) h0p1
    | succ k' =>
      have h22 : img1 L [2, 2] :=
        hL1.fact h0k2 ⟨[0] ++ List.replicate k' 2, [], by
          simp [List.replicate_succ', List.append_assoc]⟩
      exact absurd h22 (img1_no_22 hL)
  · -- S1_1
    intro v q hb hq1 hq02
    rcases img1_of_not_startsWith2 (hL1.drop_both hb.2.1)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) hb.2.1)) with ⟨u0, rfl⟩
    rcases img1_a_subst1_2_cases hL hb.1 with ⟨_, rfl⟩ | ⟨u, rfl, h0u2⟩
    · exact hb.2.2.1 (img1_has_00 hL)
    · rcases img1_of_not_startsWith2 (hL1.drop_both hq1)
        (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: q) hq1)) with ⟨p, rfl⟩
      have hp1 : L (1 :: p ++ [1]) := (img1_a_subst1_1 hL 1 p).mp hq1
      have hp02 : L (1 :: p ++ [0]) ∨ L (1 :: p ++ [2]) := by
        rcases hq02 with h0 | h2
        · exact (img1_a_subst1_0 hL 1 p).mp h0
        · exfalso
          rcases img1_a_subst1_2_cases hL h2 with ⟨h0, _⟩ | ⟨p', rfl, _⟩
          · exact absurd h0 (by decide)
          · exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left hq1)
              ⟨subst1 p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
      refine hS.S1_1 u p ⟨h0u2, ?_, ?_, ?_, ?_, ?_⟩ hp1 hp02
      · rcases (img1_a_subst1_0 hL 1 (u ++ [0])).mp hb.2.1 with h | h
        · exact hL.drop_right (w := 1 :: u ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 1 :: u ++ [0]) (by simpa [List.append_assoc] using h)
      · intro h
        rcases hL.right_ext h with ⟨b, hb'⟩
        rcases fin3_cases b with rfl | rfl | rfl
        · exact hb.2.2.1 ((img1_a_subst1_0 hL 0 (u ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb')))
        · exact hF.c0 (hL.fact hb' ⟨0 :: u, [], by simp [List.append_assoc]⟩)
        · exact hb.2.2.1 ((img1_a_subst1_0 hL 0 (u ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb')))
      · intro h
        have heq : 1 :: subst1 (u ++ [0]) ++ [2] = 1 :: (subst1 u ++ [0]) ++ [2] := by
          simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
        exact hb.2.2.2.1 (by rw [heq, img1_a_subst1_0_2 hL]; exact h)
      · intro h
        rcases hL.right_ext h with ⟨b, hb'⟩
        rcases fin3_cases b with rfl | rfl | rfl
        · exact hb.2.2.2.2.1 ((img1_a_subst1_0 hL 2 (u ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb')))
        · exact hF.c0 (hL.fact hb' ⟨2 :: u, [], by simp [List.append_assoc]⟩)
        · exact hb.2.2.2.2.1 ((img1_a_subst1_0 hL 2 (u ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb')))
      · intro h
        have heq : 2 :: subst1 (u ++ [0]) ++ [2] = 2 :: (subst1 u ++ [0]) ++ [2] := by
          simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
        exact hb.2.2.2.2.2 (by rw [heq, img1_a_subst1_0_2 hL]; exact h)
  · -- S1_0: vacuous since 1v2 forces v ends in 0, contradicting 02v1
    intro v _ hb _ _
    rcases img1_of_not_startsWith2 (hL1.drop_both hb.1)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: v) hb.1)) with ⟨u0, rfl⟩
    rcases img1_a_subst1_2_cases hL hb.1 with ⟨h0, _⟩ | ⟨u, rfl, _⟩
    · exact absurd h0 (by decide)
    · exact img1_not_ends0_of_1 hL hF.c0 (hL1.drop_left (hL1.drop_left hb.2.1))
        ⟨subst1 u, by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩

/-! ### Parikh Dominance Invariants (`DomInv`) and preservation under `S0` and `S1` -/

def L2 (L : Word → Prop) (u : Word) : Prop :=
  ∃ a1 a2 : Letter, a1 ≠ a2 ∧ L (a1 :: u) ∧ L (a2 :: u)

def R2 (L : Word → Prop) (p : Word) : Prop :=
  ∃ b1 b2 : Letter, b1 ≠ b2 ∧ L (p ++ [b1]) ∧ L (p ++ [b2])

structure DomInv (L : Word → Prop) : Prop where
  D_L2 : ∀ u p, L2 L u → R2 L p → cnt 0 u < cnt 0 p → cnt 1 u < cnt 1 p → cnt 2 u < cnt 2 p
  D_N12 : ∀ u p, N12 L u → R2 L p → cnt 0 u ≤ cnt 0 p → cnt 1 u < cnt 1 p → cnt 2 u < cnt 2 p
  D_N0 : ∀ u p, N0 L u → R2 L p → cnt 0 u < cnt 0 p → cnt 1 u ≤ cnt 1 p → cnt 2 u < cnt 2 p
  R1 : ∀ u p, N0 L u → L (p ++ [0]) → L (p ++ [2]) → cnt 1 u = 0 → cnt 0 p ≤ cnt 0 u → cnt 2 p ≤ cnt 2 u
  R1_ext : ∀ u p, N0 L u → L (2 :: p ++ [0]) → L (1 :: p ++ [2]) → cnt 1 u = 0 → cnt 0 p ≤ cnt 0 u → cnt 2 p + 1 ≤ cnt 2 u
  R3 : ∀ u p, N12 L u → L (p ++ [1]) → L (p ++ [2]) → cnt 0 u = 0 → cnt 1 p ≤ cnt 1 u → cnt 2 p ≤ cnt 2 u
  R2_u1 : ∀ u p, N0 L u → L (u ++ [1]) → L (p ++ [0]) → L (p ++ [2]) →
    cnt 1 u = 0 → cnt 0 p < cnt 0 u → cnt 2 p < cnt 2 u
  Eq_N0 : ∀ u p, N0 L u → L (p ++ [0]) → L (p ++ [2]) → parikh u = parikh p → u = p
  Eq_N12 : ∀ u p, N12 L u → (L (1 :: p ++ [1]) ∨ L (2 :: p ++ [1])) →
    (L (1 :: p ++ [2]) ∨ L (2 :: p ++ [2])) → cnt 0 u = 0 → parikh u = parikh p → u = p

lemma img0_R2_cases {L : Word → Prop} (hL : Basic L) {q : Word} (hq : R2 (img0 L) q) :
    ∃ p, (q = subst0 p ∨ q = 2 :: subst0 p) ∧ R2 L p := by
  have hL0 := img0_basic hL
  rcases hq with ⟨b1, b2, hne, hb1, hb2⟩
  have hnot0 : ¬ ∃ t, q = t ++ [0] := by
    rintro ⟨t, rfl⟩
    have hq0 : img0 L (t ++ [0]) := hL0.drop_right hb1
    have e1 := (img0_endsWith0_right hq0).mp hb1
    have e2 := (img0_endsWith0_right hq0).mp hb2
    exact hne (e1.trans e2.symm)
  rcases img0_of_not_endsWith0 (hL0.drop_right hb1) hnot0 with ⟨p, rfl⟩
  have hc1 : img0 L (subst0 (p ++ [phi0.symm b1])) := by
    rw [← img0_subst0_right_letter]; simpa using hb1
  have hc2 : img0 L (subst0 (p ++ [phi0.symm b2])) := by
    rw [← img0_subst0_right_letter]; simpa using hb2
  have hcne : phi0.symm b1 ≠ phi0.symm b2 := fun h => hne (phi0.symm.injective h)
  rw [img0_subst0_iff hL] at hc1 hc2
  cases p with
  | nil =>
    exact ⟨[], Or.inl rfl, 0, 1, by decide, hL.has0, hL.has1⟩
  | cons a p' =>
    rcases fin3_cases a with rfl | rfl | rfl
    · exact ⟨0 :: p', Or.inl rfl, phi0.symm b1, phi0.symm b2, hcne, hc1, hc2⟩
    · exact ⟨1 :: p', Or.inl rfl, phi0.symm b1, phi0.symm b2, hcne, hc1, hc2⟩
    · refine ⟨p', Or.inr rfl, phi0.symm b1, phi0.symm b2, hcne, ?_, ?_⟩
      · rcases hc1 with h | h <;> exact hL.drop_left h
      · rcases hc2 with h | h <;> exact hL.drop_left h

lemma img0_N12_decomp {L : Word → Prop} (hL : Basic L) {v : Word} (hn : N12 (img0 L) v) :
    ∃ u, v = subst0 u ∧ N0 L u := by
  have hL0 := img0_basic hL
  have hnot0 : ¬ ∃ t, v = t ++ [0] := by
    rintro ⟨t, rfl⟩
    have h12 : img0 L (1 :: t ++ [0] ++ [2]) := by
      have : img0 L ((1 :: t) ++ [0] ++ [2]) := (img0_endsWith0_right (v := 1 :: t) hn.1).mpr rfl
      simpa [List.cons_append] using this
    have h22 : img0 L (2 :: t ++ [0] ++ [2]) := by
      have : img0 L ((2 :: t) ++ [0] ++ [2]) := (img0_endsWith0_right (v := 2 :: t) hn.2.1).mpr rfl
      simpa [List.cons_append] using this
    exact hn.2.2 2 ⟨h12, h22⟩
  rcases img0_of_not_endsWith0 (hL0.drop_left hn.1) hnot0 with ⟨u, rfl⟩
  refine ⟨u, rfl, ?_, ?_, fun c hc => ?_⟩
  · simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: u)).mp hn.1
  · simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: u)).mp hn.2.1
  · exact hn.2.2 (phi0 c) ⟨(img0_subst0_1_c hL u c).mpr hc.1, (img0_subst0_2_c hL u c).mpr hc.2⟩

lemma img0_N0_decomp {L : Word → Prop} (hL : Basic L) {v : Word} (hn : N0 (img0 L) v) :
    (v = [] ∧ ¬ img0 L [1, 2] ∧ ¬ img0 L [2, 2]) ∨ ∃ u, v = 2 :: subst0 u ∧ N12 L u := by
  have hL0 := img0_basic hL
  have hnot0 : ¬ ∃ t, v = t ++ [0] := by
    rintro ⟨t, rfl⟩
    have h02 : img0 L (0 :: t ++ [0] ++ [2]) := by
      have : img0 L ((0 :: t) ++ [0] ++ [2]) := (img0_endsWith0_right (v := 0 :: t) hn.1).mpr rfl
      simpa [List.cons_append] using this
    have h12 : img0 L (1 :: t ++ [0] ++ [2]) ∨ img0 L (2 :: t ++ [0] ++ [2]) := by
      rcases hn.2.1 with h | h
      · left
        have : img0 L ((1 :: t) ++ [0] ++ [2]) := (img0_endsWith0_right (v := 1 :: t) h).mpr rfl
        simpa [List.cons_append] using this
      · right
        have : img0 L ((2 :: t) ++ [0] ++ [2]) := (img0_endsWith0_right (v := 2 :: t) h).mpr rfl
        simpa [List.cons_append] using this
    exact hn.2.2 2 ⟨h02, h12⟩
  rcases img0_of_not_endsWith0 (hL0.drop_left hn.1) hnot0 with ⟨w, rfl⟩
  rcases img0_0_subst0_cases hL hn.1 with rfl | ⟨u, rfl, h1u⟩
  · left
    refine ⟨rfl, fun h12 => hn.2.2 2 ⟨hL0.has02, Or.inl h12⟩,
      fun h22 => hn.2.2 2 ⟨hL0.has02, Or.inr h22⟩⟩
  · right
    have h2u : L (2 :: u) := by
      rcases hn.2.1 with h1 | h2
      · exact hL.drop_left (by simpa [subst0_cons, S0_val0, S0_val2] using (img0_subst0_iff hL (0 :: 2 :: u)).mp h1)
      · rcases (by simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u)).mp h2 :
            L (1 :: 2 :: u) ∨ L (2 :: 2 :: u)) with h | h <;> exact hL.drop_left h
    refine ⟨u, rfl, h1u, h2u, fun c hc => ?_⟩
    have h0c : img0 L (0 :: 2 :: subst0 u ++ [phi0 c]) := (img0_subst0_02_c hL u c).mpr hc.1
    rcases hL.left_ext hc.2 with ⟨a, ha⟩
    rcases fin3_cases a with rfl | rfl | rfl
    · exact hn.2.2 (phi0 c) ⟨h0c, Or.inl ((img0_subst0_12_c hL u c).mpr ha)⟩
    · exact hn.2.2 (phi0 c) ⟨h0c, Or.inr ((img0_subst0_22_c hL u c).mpr (Or.inl ha))⟩
    · exact hn.2.2 (phi0 c) ⟨h0c, Or.inr ((img0_subst0_22_c hL u c).mpr (Or.inr ha))⟩

lemma img0_N0_nil_false {L : Word → Prop} (hL : Basic L) : ¬ N0 (img0 L) [] := by
  intro hn
  have hL0 := img0_basic hL
  exact hn.2.2 2 ⟨hL0.has02, Or.inl (img0_has_12 hL)⟩

lemma img1_R2_cases {L : Word → Prop} (hL : Basic L) (hc0 : ¬ L [0, 1]) {q : Word} (hq : R2 (img1 L) q) :
    (∃ p, q = subst1 p ∧ R2 L p) ∨
    (∃ p, q = subst1 p ++ [0] ∧ L (p ++ [0]) ∧ L (p ++ [2])) ∨
    (∃ p, q = 2 :: subst1 p ∧ R2 L (2 :: p)) ∨
    (∃ p, q = 2 :: subst1 p ++ [0] ∧ L (2 :: p ++ [0]) ∧ L (2 :: p ++ [2])) := by
  have hL1 := img1_basic hL
  rcases hq with ⟨b1, b2, hne, hb1, hb2⟩
  by_cases hst : ∃ t, q = 2 :: t
  · rcases hst with ⟨t, rfl⟩
    rcases img1_startsWith2_decomp.mp (hL1.drop_right hb1) with ⟨p, rfl, _⟩
    by_cases he : ∃ p', p = p' ++ [0]
    · rcases he with ⟨p', rfl⟩
      have hno1 : ¬ img1 L (2 :: subst1 (p' ++ [0]) ++ [1]) := fun h =>
        img1_not_ends0_of_1 hL hc0 h
          ⟨2 :: subst1 p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
      have h02 : img1 L (2 :: subst1 (p' ++ [0]) ++ [0]) ∧ img1 L (2 :: subst1 (p' ++ [0]) ++ [2]) := by
        rcases fin3_cases b1 with rfl | rfl | rfl <;> rcases fin3_cases b2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact absurd hb2 hno1
        · exact ⟨hb1, hb2⟩
        · exact absurd hb1 hno1
        · exact absurd rfl hne
        · exact absurd hb1 hno1
        · exact ⟨hb2, hb1⟩
        · exact absurd hb2 hno1
        · exact absurd rfl hne
      have hp0 : L (2 :: p' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 2 (p' ++ [0])).mp h02.1 with h | h
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
      have hp2 : L (2 :: p' ++ [2]) := by
        have heq : 2 :: subst1 (p' ++ [0]) ++ [2] = 2 :: (subst1 p' ++ [0]) ++ [2] := by
          simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
        rw [heq, img1_a_subst1_0_2 hL] at h02
        exact h02.2
      exact Or.inr (Or.inr (Or.inr ⟨p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], hp0, hp2⟩))
    · have hno2 : ¬ img1 L (2 :: subst1 p ++ [2]) := by
        intro h2
        rcases img1_a_subst1_2_cases hL h2 with ⟨h0, _⟩ | ⟨p', rfl, _⟩
        · exact absurd h0 (by decide)
        · exact he ⟨p', rfl⟩
      have h01 : img1 L (2 :: subst1 p ++ [0]) ∧ img1 L (2 :: subst1 p ++ [1]) := by
        rcases fin3_cases b1 with rfl | rfl | rfl <;> rcases fin3_cases b2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hb1, hb2⟩
        · exact absurd hb2 hno2
        · exact ⟨hb2, hb1⟩
        · exact absurd rfl hne
        · exact absurd hb2 hno2
        · exact absurd hb1 hno2
        · exact absurd hb1 hno2
        · exact absurd rfl hne
      have hp1 : L (2 :: p ++ [1]) := (img1_a_subst1_1 hL 2 p).mp h01.2
      rcases (img1_a_subst1_0 hL 2 p).mp h01.1 with hp0 | hp2
      · exact Or.inr (Or.inr (Or.inl ⟨p, rfl, 0, 1, by decide, hp0, hp1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨p, rfl, 2, 1, by decide, hp2, hp1⟩))
  · rcases img1_of_not_startsWith2 (hL1.drop_right hb1) hst with ⟨p, rfl⟩
    by_cases he : ∃ p', p = p' ++ [0]
    · rcases he with ⟨p', rfl⟩
      have hno1 : ¬ img1 L (subst1 (p' ++ [0]) ++ [1]) := fun h =>
        img1_not_ends0_of_1 hL hc0 h
          ⟨subst1 p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil]⟩
      have h02 : img1 L (subst1 (p' ++ [0]) ++ [0]) ∧ img1 L (subst1 (p' ++ [0]) ++ [2]) := by
        rcases fin3_cases b1 with rfl | rfl | rfl <;> rcases fin3_cases b2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact absurd hb2 hno1
        · exact ⟨hb1, hb2⟩
        · exact absurd hb1 hno1
        · exact absurd rfl hne
        · exact absurd hb1 hno1
        · exact ⟨hb2, hb1⟩
        · exact absurd hb2 hno1
        · exact absurd rfl hne
      have hp0 : L (p' ++ [0]) := by
        rcases (img1_subst1_append0 hL (p' ++ [0])).mp h02.1 with h | h
        · exact hL.drop_right (w := p' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := p' ++ [0]) (by simpa [List.append_assoc] using h)
      have hp2 : L (p' ++ [2]) := by
        have : img1 L (subst1 (p' ++ [2])) := by
          simpa [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc] using h02.2
        rw [img1_subst1_iff hL] at this; simpa using this
      exact Or.inr (Or.inl ⟨p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], hp0, hp2⟩)
    · cases p using List.reverseRecOn with
      | nil => exact Or.inl ⟨[], rfl, 0, 1, by decide, hL.has0, hL.has1⟩
      | append_singleton p' c =>
        have hno2 : ¬ img1 L (subst1 (p' ++ [c]) ++ [2]) := by
          intro h2
          rcases fin3_cases c with rfl | rfl | rfl
          · exact he ⟨p', rfl⟩
          · exact img1_no_12 hL (hL1.fact h2 ⟨subst1 p', [], by
              simp [subst1_append, subst1_cons, S1_val1, subst1_nil, List.append_assoc]⟩)
          · exact img1_no_22 hL (hL1.fact h2 ⟨subst1 p' ++ [0], [], by
              simp [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc]⟩)
        have h01 : img1 L (subst1 (p' ++ [c]) ++ [0]) ∧ img1 L (subst1 (p' ++ [c]) ++ [1]) := by
          rcases fin3_cases b1 with rfl | rfl | rfl <;> rcases fin3_cases b2 with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact ⟨hb1, hb2⟩
          · exact absurd hb2 hno2
          · exact ⟨hb2, hb1⟩
          · exact absurd rfl hne
          · exact absurd hb2 hno2
          · exact absurd hb1 hno2
          · exact absurd hb1 hno2
          · exact absurd rfl hne
        have hp1 : L ((p' ++ [c]) ++ [1]) := by
          have : img1 L (subst1 ((p' ++ [c]) ++ [1])) := by
            simpa [subst1_append, subst1_cons, S1_val1, subst1_nil] using h01.2
          rw [img1_subst1_iff hL] at this; simpa using this
        rcases (img1_subst1_append0 hL (p' ++ [c])).mp h01.1 with hp0 | hp2
        · exact Or.inl ⟨p' ++ [c], rfl, 0, 1, by decide, hp0, hp1⟩
        · exact Or.inl ⟨p' ++ [c], rfl, 2, 1, by decide, hp2, hp1⟩

lemma DomInv_img0 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hS : Struct L) (hD : DomInv L) :
    DomInv (img0 L) := by
  have hL0 := img0_basic hL
  refine { D_L2 := ?_, D_N12 := ?_, D_N0 := ?_, R1 := ?_, R1_ext := ?_, R3 := ?_, R2_u1 := ?_, Eq_N0 := ?_, Eq_N12 := ?_ }
  · -- D_L2
    intro v q hv hq h0 h1
    suffices hmain : ∀ v', L2 (img0 L) v' → (¬ ∃ t, v' = t ++ [0]) →
        cnt 0 v' < cnt 0 q → cnt 1 v' < cnt 1 q → cnt 2 v' < cnt 2 q by
      by_cases he : ∃ t, v = t ++ [0]
      · rcases he with ⟨t, rfl⟩
        have hv2 : L2 (img0 L) (t ++ [0] ++ [2]) := by
          rcases hv with ⟨a1, a2, hne, ha1, ha2⟩
          refine ⟨a1, a2, hne, ?_, ?_⟩
          · simpa [List.cons_append] using (img0_endsWith0_right (v := a1 :: t) ha1).mpr rfl
          · simpa [List.cons_append] using (img0_endsWith0_right (v := a2 :: t) ha2).mpr rfl
        have hnot0 : ¬ ∃ t', t ++ [0] ++ [2] = t' ++ [0] := by
          rintro ⟨t', ht'⟩; have := congrArg List.getLast? ht'; simp at this
        have hlt := hmain (t ++ [0] ++ [2]) hv2 hnot0
          (by simpa [cnt_append, cnt_cons, cnt_nil] using h0)
          (by simpa [cnt_append, cnt_cons, cnt_nil] using h1)
        simp [cnt_append, cnt_cons, cnt_nil] at hlt ⊢
        omega
      · exact hmain v hv he h0 h1
    intro v' hv' hnot0 h0' h1'
    rcases hv' with ⟨a1, a2, hne, ha1, ha2⟩
    rcases img0_of_not_endsWith0 (hL0.drop_left ha1) hnot0 with ⟨u, rfl⟩
    rcases img0_R2_cases hL hq with ⟨p, rfl | rfl, hpR2⟩
    · -- q = subst0 p
      have hpp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hpp
      cases u with
      | nil =>
        simp [subst0_nil, cnt_nil] at h0' h1' ⊢
        omega
      | cons c u' =>
        have hu_p := parikh_subst0 (c :: u')
        simp only [parikh, M0, Prod.mk.injEq] at hu_p
        rcases fin3_cases c with rfl | rfl | rfl
        · have huL2 : L2 L (0 :: u') := by
            have h0_no : ¬ img0 L (0 :: subst0 (0 :: u')) := fun h0 => by
              rcases img0_0_subst0_cases hL h0 with heq | ⟨_, heq, _⟩ <;> simp at heq
            have h12 : img0 L (1 :: subst0 (0 :: u')) ∧ img0 L (2 :: subst0 (0 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ha1 h0_no
              · exact absurd ha1 h0_no
              · exact absurd ha2 h0_no
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ha2 h0_no
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 0 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 0 :: u')).mp h12.1
            have hL12 : L (1 :: 0 :: u') ∨ L (2 :: 0 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 0 :: u')).mp h12.2
            rcases hL12 with h | h
            · exact ⟨0, 1, by decide, hL0', h⟩
            · exact ⟨0, 2, by decide, hL0', h⟩
          have hlt := hD.D_L2 (0 :: u') p huL2 hpR2 (by omega) (by omega)
          omega
        · have huL2 : L2 L (1 :: u') := by
            have h0_no : ¬ img0 L (0 :: subst0 (1 :: u')) := fun h0 => by
              rcases img0_0_subst0_cases hL h0 with heq | ⟨_, heq, _⟩ <;> simp at heq
            have h12 : img0 L (1 :: subst0 (1 :: u')) ∧ img0 L (2 :: subst0 (1 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ha1 h0_no
              · exact absurd ha1 h0_no
              · exact absurd ha2 h0_no
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ha2 h0_no
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 1 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 1 :: u')).mp h12.1
            have hL12 : L (1 :: 1 :: u') ∨ L (2 :: 1 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 1 :: u')).mp h12.2
            rcases hL12 with h | h
            · exact ⟨0, 1, by decide, hL0', h⟩
            · exact ⟨0, 2, by decide, hL0', h⟩
          have hlt := hD.D_L2 (1 :: u') p huL2 hpR2 (by omega) (by omega)
          omega
        · -- c = 2: either 0 ∈ {a1, a2} (gives L2 L u') or {a1, a2} = {1, 2} (gives L2 L (2 :: u'))!
          by_cases h0m : img0 L (0 :: subst0 (2 :: u')) ∧
              (img0 L (1 :: subst0 (2 :: u')) ∨ img0 L (2 :: subst0 (2 :: u')))
          · have h1u' : L (1 :: u') := by
              simpa [subst0_cons, S0_val1, S0_val2] using (img0_subst0_iff hL (1 :: u')).mp h0m.1
            have h2u' : L (2 :: u') := by
              rcases h0m.2 with h1 | h2
              · exact hL.drop_left (by simpa [subst0_cons, S0_val0, S0_val2] using (img0_subst0_iff hL (0 :: 2 :: u')).mp h1)
              · rcases (by simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h2 :
                    L (1 :: 2 :: u') ∨ L (2 :: 2 :: u')) with h | h <;> exact hL.drop_left h
            have hu'L2 : L2 L u' := ⟨1, 2, by decide, h1u', h2u'⟩
            simp [cnt_cons] at hu_p
            have hlt := hD.D_L2 u' p hu'L2 hpR2 (by omega) (by omega)
            omega
          · have h12 : img0 L (1 :: subst0 (2 :: u')) ∧ img0 L (2 :: subst0 (2 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ⟨ha1, Or.inl ha2⟩ h0m
              · exact absurd ⟨ha1, Or.inr ha2⟩ h0m
              · exact absurd ⟨ha2, Or.inl ha1⟩ h0m
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ⟨ha2, Or.inr ha1⟩ h0m
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 2 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 2 :: u')).mp h12.1
            have hL12 : L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h12.2
            have huL2 : L2 L (2 :: u') := by
              rcases hL12 with h | h
              · exact ⟨0, 1, by decide, hL0', h⟩
              · exact ⟨0, 2, by decide, hL0', h⟩
            have hlt := hD.D_L2 (2 :: u') p huL2 hpR2 (by omega) (by omega)
            omega
    · -- q = 2 :: subst0 p (even easier by +1 in cnt 2!)
      have hpp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hpp
      simp only [cnt_cons] at h0' h1' ⊢
      simp at h0' h1' ⊢
      cases u with
      | nil =>
        simp [subst0_nil, cnt_nil] at h0' h1' ⊢
      | cons c u' =>
        have hu_p := parikh_subst0 (c :: u')
        simp only [parikh, M0, Prod.mk.injEq] at hu_p
        rcases fin3_cases c with rfl | rfl | rfl
        · have huL2 : L2 L (0 :: u') := by
            have h0_no : ¬ img0 L (0 :: subst0 (0 :: u')) := fun h0 => by
              rcases img0_0_subst0_cases hL h0 with heq | ⟨_, heq, _⟩ <;> simp at heq
            have h12 : img0 L (1 :: subst0 (0 :: u')) ∧ img0 L (2 :: subst0 (0 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ha1 h0_no
              · exact absurd ha1 h0_no
              · exact absurd ha2 h0_no
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ha2 h0_no
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 0 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 0 :: u')).mp h12.1
            have hL12 : L (1 :: 0 :: u') ∨ L (2 :: 0 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 0 :: u')).mp h12.2
            rcases hL12 with h | h
            · exact ⟨0, 1, by decide, hL0', h⟩
            · exact ⟨0, 2, by decide, hL0', h⟩
          have hlt := hD.D_L2 (0 :: u') p huL2 hpR2 (by omega) (by omega)
          omega
        · have huL2 : L2 L (1 :: u') := by
            have h0_no : ¬ img0 L (0 :: subst0 (1 :: u')) := fun h0 => by
              rcases img0_0_subst0_cases hL h0 with heq | ⟨_, heq, _⟩ <;> simp at heq
            have h12 : img0 L (1 :: subst0 (1 :: u')) ∧ img0 L (2 :: subst0 (1 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ha1 h0_no
              · exact absurd ha1 h0_no
              · exact absurd ha2 h0_no
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ha2 h0_no
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 1 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 1 :: u')).mp h12.1
            have hL12 : L (1 :: 1 :: u') ∨ L (2 :: 1 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 1 :: u')).mp h12.2
            rcases hL12 with h | h
            · exact ⟨0, 1, by decide, hL0', h⟩
            · exact ⟨0, 2, by decide, hL0', h⟩
          have hlt := hD.D_L2 (1 :: u') p huL2 hpR2 (by omega) (by omega)
          omega
        · by_cases h0m : img0 L (0 :: subst0 (2 :: u')) ∧
              (img0 L (1 :: subst0 (2 :: u')) ∨ img0 L (2 :: subst0 (2 :: u')))
          · have h1u' : L (1 :: u') := by
              simpa [subst0_cons, S0_val1, S0_val2] using (img0_subst0_iff hL (1 :: u')).mp h0m.1
            have h2u' : L (2 :: u') := by
              rcases h0m.2 with h1 | h2
              · exact hL.drop_left (by simpa [subst0_cons, S0_val0, S0_val2] using (img0_subst0_iff hL (0 :: 2 :: u')).mp h1)
              · rcases (by simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h2 :
                    L (1 :: 2 :: u') ∨ L (2 :: 2 :: u')) with h | h <;> exact hL.drop_left h
            have hu'L2 : L2 L u' := ⟨1, 2, by decide, h1u', h2u'⟩
            simp [cnt_cons] at hu_p
            have hlt := hD.D_L2 u' p hu'L2 hpR2 (by omega) (by omega)
            omega
          · have h12 : img0 L (1 :: subst0 (2 :: u')) ∧ img0 L (2 :: subst0 (2 :: u')) := by
              rcases fin3_cases a1 with rfl | rfl | rfl <;> rcases fin3_cases a2 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd ⟨ha1, Or.inl ha2⟩ h0m
              · exact absurd ⟨ha1, Or.inr ha2⟩ h0m
              · exact absurd ⟨ha2, Or.inl ha1⟩ h0m
              · exact absurd rfl hne
              · exact ⟨ha1, ha2⟩
              · exact absurd ⟨ha2, Or.inr ha1⟩ h0m
              · exact ⟨ha2, ha1⟩
              · exact absurd rfl hne
            have hL0' : L (0 :: 2 :: u') := by
              simpa [subst0_cons, S0_val0] using (img0_subst0_iff hL (0 :: 2 :: u')).mp h12.1
            have hL12 : L (1 :: 2 :: u') ∨ L (2 :: 2 :: u') := by
              simpa [subst0_cons, S0_val2] using (img0_subst0_iff hL (2 :: 2 :: u')).mp h12.2
            have huL2 : L2 L (2 :: u') := by
              rcases hL12 with h | h
              · exact ⟨0, 1, by decide, hL0', h⟩
              · exact ⟨0, 2, by decide, hL0', h⟩
            have hlt := hD.D_L2 (2 :: u') p huL2 hpR2 (by omega) (by omega)
            omega
  · -- D_N12
    intro v q hv hq h0 h1
    rcases img0_N12_decomp hL hv with ⟨u, rfl, huN0⟩
    rcases img0_R2_cases hL hq with ⟨p, rfl | rfl, hpR2⟩
    · have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp
      have hlt := hD.D_N0 u p huN0 hpR2 (by omega) (by omega)
      omega
    · have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp
      simp [cnt_cons] at h0 h1 ⊢
      have hlt := hD.D_N0 u p huN0 hpR2 (by omega) (by omega)
      omega
  · -- D_N0
    intro v q hv hq h0 h1
    rcases img0_N0_decomp hL hv with ⟨rfl, _, _⟩ | ⟨u, rfl, huN12⟩
    · exact absurd hv (img0_N0_nil_false hL)
    · rcases img0_R2_cases hL hq with ⟨p, rfl | rfl, hpR2⟩
      · have hu := parikh_subst0 u; have hp := parikh_subst0 p
        simp only [parikh, M0, Prod.mk.injEq] at hu hp
        simp [cnt_cons] at h0 h1 ⊢
        have hlt := hD.D_N12 u p huN12 hpR2 (by omega) (by omega)
        omega
      · have hu := parikh_subst0 u; have hp := parikh_subst0 p
        simp only [parikh, M0, Prod.mk.injEq] at hu hp
        simp [cnt_cons] at h0 h1 ⊢
        have hlt := hD.D_N12 u p huN12 hpR2 (by omega) (by omega)
        omega
  · -- R1: N0 (img0 L) v → q0, q2 ∈ img0 L → cnt 1 v = 0 → cnt 0 q ≤ cnt 0 v → cnt 2 q ≤ cnt 2 v
    intro v q hv hq0 hq2 hb0 hle
    rcases img0_N0_decomp hL hv with ⟨rfl, _, _⟩ | ⟨u, rfl, huN12⟩
    · exact absurd hv (img0_N0_nil_false hL)
    · rcases img0_of_not_endsWith0 (hL0.drop_right hq0) (img0_not_ends0_of_0 hL hq0) with ⟨p, rfl⟩
      have h0' : img0 L (subst0 (p ++ [1])) := (img0_subst0_right_letter p 1).mp hq0
      have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp hq2
      rw [img0_subst0_iff hL] at h0' h2'
      have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp
      simp [cnt_cons] at hb0 hle ⊢
      cases p with
      | nil => simp [subst0_nil, cnt_nil]
      | cons c p' =>
        rcases fin3_cases c with rfl | rfl | rfl
        · have hle' := hD.R3 u (0 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · have hle' := hD.R3 u (1 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · have hp1 : L (p' ++ [1]) := by rcases h0' with h | h <;> exact hL.drop_left h
          have hp2 : L (p' ++ [2]) := by rcases h2' with h | h <;> exact hL.drop_left h
          simp [cnt_cons] at hp
          have hle' := hD.R3 u p' huN12 hp1 hp2 (by omega) (by omega)
          omega
  · -- R1_ext: N0 (img0 L) v → 2q0, 1q2 ∈ img0 L → cnt 1 v = 0 → cnt 0 q ≤ cnt 0 v → cnt 2 q + 1 ≤ cnt 2 v
    intro v q hv h2q0 h1q2 hb0 hle
    rcases img0_N0_decomp hL hv with ⟨rfl, _, _⟩ | ⟨u, rfl, huN12⟩
    · exact absurd hv (img0_N0_nil_false hL)
    · have hq0 : img0 L (q ++ [0]) := hL0.drop_left h2q0
      rcases img0_of_not_endsWith0 (hL0.drop_right hq0) (img0_not_ends0_of_0 hL hq0) with ⟨p, rfl⟩
      have h2p1 : img0 L (2 :: subst0 (p ++ [1])) := by
        have h2p02 : img0 L ((2 :: subst0 p) ++ [0] ++ [2]) :=
          (img0_endsWith0_right (v := 2 :: subst0 p) (by simpa [List.cons_append] using h2q0)).mpr rfl
        simpa [subst0_append, subst0_cons, S0_val1, subst0_nil, List.cons_append, List.append_assoc] using h2p02
      have hp1 : L (p ++ [1]) := by
        have h' : img0 L (subst0 (2 :: (p ++ [1]))) := by
          simpa [subst0_cons, S0_val2] using h2p1
        rcases (img0_subst0_iff hL (2 :: (p ++ [1]))).mp h' with h | h <;> exact hL.drop_left h
      have hp2 : L (p ++ [2]) := by
        have h' : img0 L (subst0 (0 :: (p ++ [2]))) := by
          simpa [subst0_append, subst0_cons, S0_val0, S0_val2, subst0_nil, List.cons_append] using h1q2
        exact hL.drop_left ((img0_subst0_iff hL (0 :: (p ++ [2]))).mp h')
      have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp
      simp [cnt_cons] at hb0 hle ⊢
      have hle' := hD.R3 u p huN12 hp1 hp2 (by omega) (by omega)
      omega
  · -- R3: N12 (img0 L) v → q1, q2 ∈ img0 L → cnt 0 v = 0 → cnt 1 q ≤ cnt 1 v → cnt 2 q ≤ cnt 2 v
    intro v q hv hq1 hq2 ha0 hle
    rcases img0_N12_decomp hL hv with ⟨u, rfl, huN0⟩
    rcases img0_of_not_endsWith0 (hL0.drop_right hq1) (img0_not_ends0_of_1 hL hq1) with ⟨p, rfl⟩
    have h1' : img0 L (subst0 (p ++ [0])) := (img0_subst0_right_letter p 0).mp hq1
    have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp hq2
    rw [img0_subst0_iff hL] at h1' h2'
    have hu := parikh_subst0 u; have hp := parikh_subst0 p
    simp only [parikh, M0, Prod.mk.injEq] at hu hp
    cases p with
    | nil => simp [subst0_nil, cnt_nil]
    | cons c p' =>
      rcases fin3_cases c with rfl | rfl | rfl
      · have hz := hS.Z1 (0 :: p') h1' h2'
        have hle' := hD.R1 u (0 :: p') huN0 h1' h2' (by omega) (by omega); omega
      · have hz := hS.Z1 (1 :: p') h1' h2'
        have hle' := hD.R1 u (1 :: p') huN0 h1' h2' (by omega) (by omega); omega
      · have hp20 : L (2 :: p' ++ [0]) := by
          rcases h1' with h10 | h20
          · rcases h2' with h12 | h22
            · exact absurd ⟨h10, h12⟩ (hF.d1 p')
            · exact absurd ⟨h10, h22⟩ (hF.c6s p')
          · exact h20
        have hp0 : L (p' ++ [0]) := hL.drop_left hp20
        have hp2 : L (p' ++ [2]) := by rcases h2' with h | h <;> exact hL.drop_left h
        have hz := hS.Z1 p' hp0 hp2
        simp [cnt_cons] at hp
        rcases h2' with h12 | h22
        · have hle' := hD.R1_ext u p' huN0 hp20 h12 (by omega) (by omega)
          omega
        · have hle' := hD.R1 u (2 :: p') huN0 hp20 h22 (by omega) (by simpa [cnt_cons] using (by omega : cnt 0 p' ≤ cnt 0 u))
          simp [cnt_cons] at hle'
          omega
  · -- R2_u1
    intro v q hv _ hq0 hq2 hb0 hlt
    rcases img0_N0_decomp hL hv with ⟨rfl, _, _⟩ | ⟨u, rfl, huN12⟩
    · exact absurd hv (img0_N0_nil_false hL)
    · rcases img0_of_not_endsWith0 (hL0.drop_right hq0) (img0_not_ends0_of_0 hL hq0) with ⟨p, rfl⟩
      have h0' : img0 L (subst0 (p ++ [1])) := (img0_subst0_right_letter p 1).mp hq0
      have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp hq2
      rw [img0_subst0_iff hL] at h0' h2'
      have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp
      simp [cnt_cons] at hb0 hlt ⊢
      cases p with
      | nil => simp [subst0_nil, cnt_nil] at hlt ⊢
      | cons c p' =>
        rcases fin3_cases c with rfl | rfl | rfl
        · have hle' := hD.R3 u (0 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · have hle' := hD.R3 u (1 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · have hp1 : L (p' ++ [1]) := by rcases h0' with h | h <;> exact hL.drop_left h
          have hp2 : L (p' ++ [2]) := by rcases h2' with h | h <;> exact hL.drop_left h
          simp [cnt_cons] at hp
          have hle' := hD.R3 u p' huN12 hp1 hp2 (by omega) (by omega)
          omega
  · -- Eq_N0
    intro v q hv hq0 hq2 hpar
    rcases img0_N0_decomp hL hv with ⟨rfl, _, _⟩ | ⟨u, rfl, huN12⟩
    · exact absurd hv (img0_N0_nil_false hL)
    · rcases img0_of_not_endsWith0 (hL0.drop_right hq0) (img0_not_ends0_of_0 hL hq0) with ⟨p, rfl⟩
      have h0' : img0 L (subst0 (p ++ [1])) := (img0_subst0_right_letter p 1).mp hq0
      have h2' : img0 L (subst0 (p ++ [2])) := (img0_subst0_right_letter p 2).mp hq2
      rw [img0_subst0_iff hL] at h0' h2'
      have hu := parikh_subst0 u; have hp := parikh_subst0 p
      simp only [parikh, M0, Prod.mk.injEq] at hu hp hpar
      simp [cnt_cons] at hpar
      have hz1 : cnt 1 (subst0 p) = 0 := (Struct_img0 hL hF hS).Z1 (subst0 p) hq0 hq2
      cases p with
      | nil => simp [subst0_nil, cnt_nil] at hpar
      | cons c p' =>
        rcases fin3_cases c with rfl | rfl | rfl
        · have hle' := hD.R3 u (0 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · have hle' := hD.R3 u (1 :: p') huN12 h0' h2' (by omega) (by omega); omega
        · simp [cnt_cons] at hp
          have hpar' : parikh u = parikh p' := by
            simp only [parikh, Prod.mk.injEq]
            omega
          have heq := hD.Eq_N12 u p' huN12 h0' h2' (by omega) hpar'
          subst heq
          simp [subst0_cons, S0_val2]
  · -- Eq_N12
    intro v q hv hq1 hq2 ha0 hpar
    rcases img0_N12_decomp hL hv with ⟨u, rfl, huN0⟩
    have hq1' : img0 L (q ++ [1]) := by rcases hq1 with h | h <;> exact hL0.drop_left h
    rcases img0_of_not_endsWith0 (hL0.drop_right hq1') (img0_not_ends0_of_1 hL hq1') with ⟨p, rfl⟩
    have hu := parikh_subst0 u; have hp := parikh_subst0 p
    simp only [parikh, M0, Prod.mk.injEq] at hu hp hpar
    have hpar' : parikh u = parikh p := by
      simp only [parikh, Prod.mk.injEq]; omega
    have hp0 : L (p ++ [0]) := by
      rcases hq1 with h | h
      · have h' : img0 L (subst0 (0 :: (p ++ [0]))) := by
          simpa [subst0_append, subst0_cons, S0_val0, subst0_nil, List.cons_append] using h
        exact hL.drop_left ((img0_subst0_iff hL (0 :: (p ++ [0]))).mp h')
      · have h' : img0 L (subst0 (2 :: (p ++ [0]))) := by
          simpa [subst0_append, subst0_cons, S0_val0, S0_val2, subst0_nil, List.cons_append] using h
        rcases (img0_subst0_iff hL (2 :: (p ++ [0]))).mp h' with h0 | h0 <;> exact hL.drop_left h0
    have hp2 : L (p ++ [2]) := by
      rcases hq2 with h | h
      · have h' : img0 L (subst0 (0 :: (p ++ [2]))) := by
          simpa [subst0_append, subst0_cons, S0_val0, S0_val2, subst0_nil, List.cons_append] using h
        exact hL.drop_left ((img0_subst0_iff hL (0 :: (p ++ [2]))).mp h')
      · have h' : img0 L (subst0 (2 :: (p ++ [2]))) := by
          simpa [subst0_append, subst0_cons, S0_val2, subst0_nil, List.cons_append] using h
        rcases (img0_subst0_iff hL (2 :: (p ++ [2]))).mp h' with h0 | h0 <;> exact hL.drop_left h0
    have heq := hD.Eq_N0 u p huN0 hp0 hp2 hpar'
    rw [heq]

lemma N0S1.to_N0 {L : Word → Prop} {u : Word} (h : N0S1 L u) : N0 L u := by
  refine ⟨h.1, h.2.1, fun b hb => ?_⟩
  rcases h.2.2 with ⟨_, h00, h02, h11, h21⟩ | ⟨h01, _, h10, h12, h20, h22⟩
  · rcases fin3_cases b with rfl | rfl | rfl
    · exact h00 hb.1
    · rcases hb.2 with h1 | h2
      · exact h11 h1
      · exact h21 h2
    · exact h02 hb.1
  · rcases fin3_cases b with rfl | rfl | rfl
    · rcases hb.2 with h1 | h2
      · exact h10 h1
      · exact h20 h2
    · exact h01 hb.1
    · rcases hb.2 with h1 | h2
      · exact h12 h1
      · exact h22 h2

lemma N0S1.has_u1 {L : Word → Prop} (hL : Basic L) {u : Word} (h : N0S1 L u) : L (u ++ [1]) := by
  rcases h.2.2 with ⟨h01, _⟩ | ⟨_, h12, _⟩
  · exact hL.drop_left h01
  · rcases h12 with h1 | h2
    · exact hL.drop_left h1
    · exact hL.drop_left h2

lemma img1_a_subst1_of_not_ends0 {L : Word → Prop} (hL : Basic L) {u : Word}
    (he : ¬ ∃ u', u = u' ++ [0]) (a : Letter) (h : img1 L (a :: subst1 u)) : L (a :: u) := by
  cases u with
  | nil =>
    rcases fin3_cases a with rfl | rfl | rfl
    · exact hL.has0
    · exact hL.has1
    · exact hL.has2
  | cons b u' =>
    rw [img1_cons_subst1] at h
    refine (img1_subst1_not_ends0 hL ?_).mp h
    rintro ⟨t, ht⟩
    cases t with
    | nil => simp at ht
    | cons c t' => exact he ⟨t', (List.cons.inj ht).2⟩

lemma img1_no_p12_of_ne_nil {L : Word → Prop} (hL : Basic L) (hc0 : ¬ L [0, 1]) {q : Word}
    (hq : q ≠ []) (h1 : img1 L (q ++ [1])) (h2 : img1 L (q ++ [2])) : False := by
  have hL1 := img1_basic hL
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hq) with ⟨c, r, hcr⟩
  have hqe : q = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
  subst hqe
  have hc : c = 0 := (img1_startsWith2_left (v := []) hL1.has2).mp
    (hL1.fact h2 ⟨r.reverse, [], by simp [List.append_assoc]⟩)
  subst hc
  exact img1_not_ends0_of_1 hL hc0 h1 ⟨r.reverse, rfl⟩

lemma img1_q02_cases {L : Word → Prop} (hL : Basic L) {q : Word} (hne : q ≠ [])
    (h0 : img1 L (q ++ [0])) (h2 : img1 L (q ++ [2])) :
    (∃ p, q = subst1 p ++ [0] ∧ L (p ++ [0]) ∧ L (p ++ [2])) ∨
    (∃ p, q = 2 :: subst1 p ++ [0] ∧ L (2 :: p ++ [0]) ∧ L (2 :: p ++ [2])) := by
  have hL1 := img1_basic hL
  by_cases hst : ∃ t, q = 2 :: t
  · rcases hst with ⟨t, rfl⟩
    rcases img1_startsWith2_decomp.mp (hL1.drop_right h0) with ⟨p, rfl, _⟩
    rcases img1_a_subst1_2_cases hL h2 with ⟨h02, _⟩ | ⟨p', rfl, hp2⟩
    · exact absurd h02 (by decide)
    · have hp0 : L (2 :: p' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 2 (p' ++ [0])).mp h0 with h | h
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
      exact Or.inr ⟨p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], hp0, hp2⟩
  · rcases img1_of_not_startsWith2 (hL1.drop_right h0) hst with ⟨p, rfl⟩
    cases p using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton p' c =>
      rcases fin3_cases c with rfl | rfl | rfl
      · have hp0 : L (p' ++ [0]) := by
          rcases (img1_subst1_append0 hL (p' ++ [0])).mp h0 with h | h
          · exact hL.drop_right (w := p' ++ [0]) (by simpa [List.append_assoc] using h)
          · exact hL.drop_right (w := p' ++ [0]) (by simpa [List.append_assoc] using h)
        have hp2 : L (p' ++ [2]) := by
          have : img1 L (subst1 (p' ++ [2])) := by
            simpa [subst1_append, subst1_cons, S1_val0, S1_val2, subst1_nil, List.append_assoc] using h2
          rw [img1_subst1_iff hL] at this; simpa using this
        exact Or.inl ⟨p', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], hp0, hp2⟩
      · exact absurd (hL1.fact h2 ⟨subst1 p', [], by
            simp [subst1_append, subst1_cons, S1_val1, subst1_nil, List.append_assoc]⟩) (img1_no_12 hL)
      · exact absurd (hL1.fact h2 ⟨subst1 p' ++ [0], [], by
            simp [subst1_append, subst1_cons, S1_val2, subst1_nil, List.append_assoc]⟩) (img1_no_22 hL)

lemma img1_L2_decomp {L : Word → Prop} (hL : Basic L) {v : Word} (hv : L2 (img1 L) v) :
    (∃ u, v = subst1 u ∧ L2 L u) ∨ (∃ u, v = subst1 u ++ [0] ∧ L2 L u) := by
  have hL1 := img1_basic hL
  rcases hv with ⟨a1, a2, hne, ha1, ha2⟩
  have hnot2 : ¬ ∃ t, v = 2 :: t := by
    rintro ⟨t, rfl⟩
    have e1 := (img1_startsWith2_left (hL1.drop_left ha1)).mp ha1
    have e2 := (img1_startsWith2_left (hL1.drop_left ha2)).mp ha2
    exact hne (e1.trans e2.symm)
  rcases img1_of_not_startsWith2 (hL1.drop_left ha1) hnot2 with ⟨u, rfl⟩
  by_cases he : ∃ u', u = u' ++ [0]
  · rcases he with ⟨u', rfl⟩
    have ha1' : L (a1 :: u') := by
      rcases (img1_a_subst1_0 hL a1 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using ha1) with h | h
      · exact hL.drop_right (w := a1 :: u') h
      · exact hL.drop_right (w := a1 :: u') h
    have ha2' : L (a2 :: u') := by
      rcases (img1_a_subst1_0 hL a2 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using ha2) with h | h
      · exact hL.drop_right (w := a2 :: u') h
      · exact hL.drop_right (w := a2 :: u') h
    exact Or.inr ⟨u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], a1, a2, hne, ha1', ha2'⟩
  · exact Or.inl ⟨u, rfl, a1, a2, hne,
      img1_a_subst1_of_not_ends0 hL he a1 ha1, img1_a_subst1_of_not_ends0 hL he a2 ha2⟩

lemma img1_N12_decomp {L : Word → Prop} (hL : Basic L) {v : Word} (hv : N12 (img1 L) v) :
    (∃ u, v = subst1 u ∧ N12 L u) ∨ (∃ u, v = subst1 u ++ [0] ∧ L2 L u) := by
  have hL1 := img1_basic hL
  rcases img1_of_not_startsWith2 (hL1.drop_left hv.1) (img1_not_starts2_of_1 hL hv.1) with ⟨u, rfl⟩
  by_cases he : ∃ u', u = u' ++ [0]
  · rcases he with ⟨u', rfl⟩
    have h1 : L (1 :: u') := by
      rcases (img1_a_subst1_0 hL 1 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using hv.1) with h | h
      · exact hL.drop_right (w := 1 :: u') h
      · exact hL.drop_right (w := 1 :: u') h
    have h2 : L (2 :: u') := by
      rcases (img1_a_subst1_0 hL 2 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using hv.2.1) with h | h
      · exact hL.drop_right (w := 2 :: u') h
      · exact hL.drop_right (w := 2 :: u') h
    exact Or.inr ⟨u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil], 1, 2, by decide, h1, h2⟩
  · have h1 : L (1 :: u) := img1_a_subst1_of_not_ends0 hL he 1 hv.1
    have h2 : L (2 :: u) := img1_a_subst1_of_not_ends0 hL he 2 hv.2.1
    refine Or.inl ⟨u, rfl, h1, h2, fun b hb => ?_⟩
    rcases fin3_cases b with rfl | rfl | rfl
    · exact hv.2.2 0 ⟨(img1_a_subst1_0 hL 1 u).mpr (Or.inl hb.1), (img1_a_subst1_0 hL 2 u).mpr (Or.inl hb.2)⟩
    · exact hv.2.2 1 ⟨(img1_a_subst1_1 hL 1 u).mpr hb.1, (img1_a_subst1_1 hL 2 u).mpr hb.2⟩
    · exact hv.2.2 0 ⟨(img1_a_subst1_0 hL 1 u).mpr (Or.inr hb.1), (img1_a_subst1_0 hL 2 u).mpr (Or.inr hb.2)⟩

lemma img1_N0_decomp {L : Word → Prop} (hL : Basic L) (hF : Forb L) {v : Word} (hv : N0 (img1 L) v) :
    (∃ u, v = subst1 u ∧ (¬ ∃ t, u = t ++ [0]) ∧ N0S1 L u) ∨
    (∃ u, v = subst1 u ++ [0] ∧ N0 L u) := by
  have hL1 := img1_basic hL
  have hnot2 : ¬ ∃ t, v = 2 :: t := by
    rcases hv.2.1 with h | h
    · exact img1_not_starts2_of_1 hL h
    · exact img1_not_starts2_of_2 hL h
  rcases img1_of_not_startsWith2 (hL1.drop_left hv.1) hnot2 with ⟨u, rfl⟩
  by_cases he : ∃ u', u = u' ++ [0]
  · rcases he with ⟨u', rfl⟩
    have h0 : L (0 :: u' ++ [0]) ∨ L (0 :: u' ++ [2]) :=
      (img1_a_subst1_0 hL 0 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using hv.1)
    have h12 : L (1 :: u' ++ [0]) ∨ L (1 :: u' ++ [2]) ∨ L (2 :: u' ++ [0]) ∨ L (2 :: u' ++ [2]) := by
      rcases hv.2.1 with h1 | h2
      · rcases (img1_a_subst1_0 hL 1 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using h1) with ha | ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl ha)
      · rcases (img1_a_subst1_0 hL 2 u').mp (by simpa [subst1_append, subst1_cons, S1_val0, subst1_nil] using h2) with ha | ha
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr ha))
    have hExt0 : ∀ a : Letter, L (a :: u' ++ [0]) → img1 L (a :: subst1 (u' ++ [0]) ++ [0]) := by
      intro a ha
      rcases hL.right_ext ha with ⟨b, hb⟩
      rcases fin3_cases b with rfl | rfl | rfl
      · exact (img1_a_subst1_0 hL a (u' ++ [0])).mpr (Or.inl (by simpa [List.append_assoc] using hb))
      · exact absurd (hL.fact hb ⟨a :: u', [], by simp [List.append_assoc]⟩) hF.c0
      · exact (img1_a_subst1_0 hL a (u' ++ [0])).mpr (Or.inr (by simpa [List.append_assoc] using hb))
    have hExt2 : ∀ a : Letter, L (a :: u' ++ [2]) → img1 L (a :: subst1 (u' ++ [0]) ++ [2]) := by
      intro a ha
      have heq : a :: subst1 (u' ++ [0]) ++ [2] = a :: (subst1 u' ++ [0]) ++ [2] := by
        simp [subst1_append, subst1_cons, S1_val0, subst1_nil]
      rw [heq, img1_a_subst1_0_2 hL]
      exact ha
    have hdisj0 : ¬ (L (0 :: u' ++ [0]) ∧ (L (1 :: u' ++ [0]) ∨ L (2 :: u' ++ [0]))) := by
      rintro ⟨ha0, h1 | h2⟩
      · exact hv.2.2 0 ⟨hExt0 0 ha0, Or.inl (hExt0 1 h1)⟩
      · exact hv.2.2 0 ⟨hExt0 0 ha0, Or.inr (hExt0 2 h2)⟩
    have hdisj2 : ¬ (L (0 :: u' ++ [2]) ∧ (L (1 :: u' ++ [2]) ∨ L (2 :: u' ++ [2]))) := by
      rintro ⟨ha0, h1 | h2⟩
      · exact hv.2.2 2 ⟨hExt2 0 ha0, Or.inl (hExt2 1 h1)⟩
      · exact hv.2.2 2 ⟨hExt2 0 ha0, Or.inr (hExt2 2 h2)⟩
    exact Or.inr ⟨u', by simp [subst1_append, subst1_cons, S1_val0, subst1_nil],
      Forb.N0_02_imp_N0 hL hF ⟨h0, h12, hdisj0, hdisj2⟩⟩
  · have h0u : L (0 :: u) := img1_a_subst1_of_not_ends0 hL he 0 hv.1
    have h12u : L (1 :: u) ∨ L (2 :: u) := by
      rcases hv.2.1 with h1 | h2
      · exact Or.inl (img1_a_subst1_of_not_ends0 hL he 1 h1)
      · exact Or.inr (img1_a_subst1_of_not_ends0 hL he 2 h2)
    have hdisj0 : ¬ ((L (0 :: u ++ [0]) ∨ L (0 :: u ++ [2])) ∧
        (L (1 :: u ++ [0]) ∨ L (1 :: u ++ [2]) ∨ L (2 :: u ++ [0]) ∨ L (2 :: u ++ [2]))) := by
      rintro ⟨ha, hb⟩
      have ha' : img1 L (0 :: subst1 u ++ [0]) := (img1_a_subst1_0 hL 0 u).mpr ha
      rcases hb with h | h | h | h
      · exact hv.2.2 0 ⟨ha', Or.inl ((img1_a_subst1_0 hL 1 u).mpr (Or.inl h))⟩
      · exact hv.2.2 0 ⟨ha', Or.inl ((img1_a_subst1_0 hL 1 u).mpr (Or.inr h))⟩
      · exact hv.2.2 0 ⟨ha', Or.inr ((img1_a_subst1_0 hL 2 u).mpr (Or.inl h))⟩
      · exact hv.2.2 0 ⟨ha', Or.inr ((img1_a_subst1_0 hL 2 u).mpr (Or.inr h))⟩
    have hdisj1 : ¬ (L (0 :: u ++ [1]) ∧ (L (1 :: u ++ [1]) ∨ L (2 :: u ++ [1]))) := by
      rintro ⟨ha, h1 | h2⟩
      · exact hv.2.2 1 ⟨(img1_a_subst1_1 hL 0 u).mpr ha, Or.inl ((img1_a_subst1_1 hL 1 u).mpr h1)⟩
      · exact hv.2.2 1 ⟨(img1_a_subst1_1 hL 0 u).mpr ha, Or.inr ((img1_a_subst1_1 hL 2 u).mpr h2)⟩
    refine Or.inl ⟨u, rfl, he, h0u, h12u, ?_⟩
    by_cases h002 : L (0 :: u ++ [0]) ∨ L (0 :: u ++ [2])
    · right
      have hno10 : ¬ L (1 :: u ++ [0]) := fun h => hdisj0 ⟨h002, Or.inl h⟩
      have hno12 : ¬ L (1 :: u ++ [2]) := fun h => hdisj0 ⟨h002, Or.inr (Or.inl h)⟩
      have hno20 : ¬ L (2 :: u ++ [0]) := fun h => hdisj0 ⟨h002, Or.inr (Or.inr (Or.inl h))⟩
      have hno22 : ¬ L (2 :: u ++ [2]) := fun h => hdisj0 ⟨h002, Or.inr (Or.inr (Or.inr h))⟩
      have h12_1 : L (1 :: u ++ [1]) ∨ L (2 :: u ++ [1]) := by
        rcases h12u with h1 | h2
        · rcases (hL.mem_left_iff_exists_B u 1).mp h1 with h | h | h
          · exact absurd h hno10
          · exact Or.inl h
          · exact absurd h hno12
        · rcases (hL.mem_left_iff_exists_B u 2).mp h2 with h | h | h
          · exact absurd h hno20
          · exact Or.inr h
          · exact absurd h hno22
      exact ⟨fun h01 => hdisj1 ⟨h01, h12_1⟩, h12_1, hno10, hno12, hno20, hno22⟩
    · left
      have hno00 : ¬ L (0 :: u ++ [0]) := fun h => h002 (Or.inl h)
      have hno02 : ¬ L (0 :: u ++ [2]) := fun h => h002 (Or.inr h)
      have h01 : L (0 :: u ++ [1]) := by
        rcases (hL.mem_left_iff_exists_B u 0).mp h0u with h | h | h
        · exact absurd h hno00
        · exact h
        · exact absurd h hno02
      exact ⟨h01, hno00, hno02, fun h => hdisj1 ⟨h01, Or.inl h⟩, fun h => hdisj1 ⟨h01, Or.inr h⟩⟩

lemma DomInv_img1 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hS : Struct L) (hD : DomInv L) :
    DomInv (img1 L) := by
  have hL1 := img1_basic hL
  refine { D_L2 := ?_, D_N12 := ?_, D_N0 := ?_, R1 := ?_, R1_ext := ?_, R3 := ?_, R2_u1 := ?_, Eq_N0 := ?_, Eq_N12 := ?_ }
  · -- D_L2
    intro v q hv hq h0 h1
    rcases img1_L2_decomp hL hv with ⟨u, rfl, huL2⟩ | ⟨u, rfl, huL2⟩
    · rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        by_contra hge
        have hlt := hD.D_L2 u p huL2 hpR2 (by omega) (by omega)
        omega
      · have hz := hS.Z1 p hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_cons] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_L2 u (2 :: p) huL2 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hz := hS.Z1 (2 :: p) hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1 hz; omega
    · rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_L2 u p huL2 hpR2 (by omega) (by omega)
        omega
      · have hz := hS.Z1 p hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_L2 u (2 :: p) huL2 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hz := hS.Z1 (2 :: p) hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1 hz; omega
  · -- D_N12
    intro v q hv hq h0 h1
    rcases img1_N12_decomp hL hv with ⟨u, rfl, huN12⟩ | ⟨u, rfl, huL2⟩
    · rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        by_contra hge
        have hlt := hD.D_N12 u p huN12 hpR2 (by omega) (by omega)
        omega
      · have hz := hS.Z1 p hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_cons] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N12 u (2 :: p) huN12 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hz := hS.Z1 (2 :: p) hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1 hz; omega
    · rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_L2 u p huL2 hpR2 (by omega) (by omega)
        omega
      · have hz := hS.Z1 p hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_L2 u (2 :: p) huL2 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hz := hS.Z1 (2 :: p) hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_append, cnt_cons, cnt_nil] at h1 hz; omega
  · -- D_N0
    intro v q hv hq h0 h1
    rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
    · have huN0 := huS1.to_N0
      rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        by_contra hge
        have hlt := hD.D_N0 u p huN0 hpR2 (by omega) (by omega)
        omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        have hz := hS.Z1 p hp0 hp2
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        by_cases hlt0 : cnt 0 u < cnt 0 p
        · have hlt := hD.D_N0 u p huN0 ⟨0, 2, by decide, hp0, hp2⟩ hlt0 (by omega)
          omega
        · have hpar : parikh u = parikh p := by
            simp only [parikh, Prod.mk.injEq]; omega
          have heq := hD.Eq_N0 u p huN0 hp0 hp2 hpar
          subst heq
          exact Forb.N0S1_and_p02_false hL hF huS1 hp0 hp2
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_cons] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u (2 :: p) huN0 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u (2 :: p) huN0 ⟨0, 2, by decide, hp0, hp2⟩
          (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
    · rcases img1_R2_cases hL hF.c0 hq with ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hpR2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u p huN0 hpR2 (by omega) (by omega)
        omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u p huN0 ⟨0, 2, by decide, hp0, hp2⟩ (by omega) (by omega)
        omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u (2 :: p) huN0 hpR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
      · have hu := parikh_subst1 u; have hp := parikh_subst1 p
        simp only [parikh, M1, Prod.mk.injEq] at hu hp
        simp [cnt_append, cnt_cons, cnt_nil] at h0 h1 ⊢
        by_contra hge
        have hlt := hD.D_N0 u (2 :: p) huN0 ⟨0, 2, by decide, hp0, hp2⟩
          (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
        simp [cnt_cons] at hlt; omega
  · -- R1
    intro v q hv hq0 hq2 hb0 hle
    by_cases hnil : q = []
    · subst hnil; simp [cnt_nil]
    · rcases img1_q02_cases hL hnil hq0 hq2 with ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hp0, hp2⟩
      · rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
        · have hu := parikh_subst1 u; have hp := parikh_subst1 p
          simp only [parikh, M1, Prod.mk.injEq] at hu hp
          simp [cnt_append, cnt_cons, cnt_nil] at hb0 hle ⊢
          by_contra hlt
          have hle' := hD.R1 u p huS1.to_N0 hp0 hp2 (by omega) (by omega)
          omega
        · have hu := parikh_subst1 u; have hp := parikh_subst1 p
          simp only [parikh, M1, Prod.mk.injEq] at hu hp
          simp [cnt_append, cnt_cons, cnt_nil] at hb0 hle ⊢
          by_contra hlt
          have hle' := hD.R1 u p huN0 hp0 hp2 (by omega) (by omega)
          omega
      · rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
        · have hu := parikh_subst1 u; have hp := parikh_subst1 p
          simp only [parikh, M1, Prod.mk.injEq] at hu hp
          simp [cnt_append, cnt_cons, cnt_nil] at hb0 hle ⊢
          by_contra hlt
          have hle' := hD.R1 u (2 :: p) huS1.to_N0 hp0 hp2 (by omega) (by simp [cnt_cons]; omega)
          simp [cnt_cons] at hle'; omega
        · have hu := parikh_subst1 u; have hp := parikh_subst1 p
          simp only [parikh, M1, Prod.mk.injEq] at hu hp
          simp [cnt_append, cnt_cons, cnt_nil] at hb0 hle ⊢
          by_contra hlt
          have hle' := hD.R1 u (2 :: p) huN0 hp0 hp2 (by omega) (by simp [cnt_cons]; omega)
          simp [cnt_cons] at hle'; omega
  · -- R1_ext
    intro v q hv h2q0 h1q2 hb0 hle
    rcases img1_of_not_startsWith2 (hL1.drop_both h1q2)
      (img1_not_starts2_of_1 hL (hL1.drop_right (w := 1 :: q) h1q2)) with ⟨p, rfl⟩
    rcases img1_a_subst1_2_cases hL h1q2 with ⟨h10, _⟩ | ⟨p', rfl, hp12⟩
    · exact absurd h10 (by decide)
    · have hp20 : L (2 :: p' ++ [0]) := by
        rcases (img1_a_subst1_0 hL 2 (p' ++ [0])).mp h2q0 with h | h
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
        · exact hL.drop_right (w := 2 :: p' ++ [0]) (by simpa [List.append_assoc] using h)
      have hp := parikh_subst1 (p' ++ [0])
      simp only [parikh, M1, Prod.mk.injEq] at hp
      simp [cnt_append, cnt_cons, cnt_nil] at hp
      rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
      · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
        by_contra hlt
        have hle' := hD.R1_ext u p' huS1.to_N0 hp20 hp12 (by omega) (by omega)
        omega
      · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
        simp [cnt_append, cnt_cons, cnt_nil] at hb0 hle ⊢
        by_contra hlt
        have hle' := hD.R1_ext u p' huN0 hp20 hp12 (by omega) (by omega)
        omega
  · -- R3
    intro v q _ hq1 hq2 _ _
    by_cases hnil : q = []
    · subst hnil; simp [cnt_nil]
    · exact absurd hq2 (fun h2 => img1_no_p12_of_ne_nil hL hF.c0 hnil hq1 h2)
  · -- R2_u1
    intro v q hv hv1 hq0 hq2 hb0 hlt
    rcases img1_N0_decomp hL hF hv with ⟨u, rfl, hno0, huS1⟩ | ⟨u, rfl, _⟩
    · have hu1 : L (u ++ [1]) := huS1.has_u1 hL
      have huN0 := huS1.to_N0
      have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
      by_cases hnil : q = []
      · subst hnil
        simp [cnt_nil] at hlt ⊢
        by_contra hc0
        have hc0' : cnt 2 u = 0 := by omega
        have hlen : u.length > 0 := by have := cnt_sum_eq_length u; omega
        rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos hlen)) with ⟨c, r, hcr⟩
        have hue : u = r.reverse ++ [c] := by simpa using congrArg List.reverse hcr
        have hc_mem : c ∈ u := by rw [hue]; simp
        rcases fin3_cases c with rfl | rfl | rfl
        · exact hno0 ⟨r.reverse, hue⟩
        · have : 0 < cnt 1 u := List.count_pos_iff.mpr hc_mem; omega
        · have : 0 < cnt 2 u := List.count_pos_iff.mpr hc_mem; omega
      · rcases img1_q02_cases hL hnil hq0 hq2 with ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hp0, hp2⟩
        · have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
          simp [cnt_append, cnt_cons, cnt_nil] at hlt ⊢
          by_contra hge
          have hlt' := hD.R2_u1 u p huN0 hu1 hp0 hp2 (by omega) (by omega)
          omega
        · have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
          simp [cnt_append, cnt_cons, cnt_nil] at hlt ⊢
          by_contra hge
          have hlt' := hD.R2_u1 u (2 :: p) huN0 hu1 hp0 hp2 (by omega) (by simp [cnt_cons]; omega)
          simp [cnt_cons] at hlt'; omega
    · exact absurd ⟨subst1 u, rfl⟩ (img1_not_ends0_of_1 hL hF.c0 hv1)
  · -- Eq_N0
    intro v q hv hq0 hq2 hpar
    by_cases hnil : q = []
    · subst hnil
      simp only [parikh, cnt_nil, Prod.mk.injEq] at hpar
      have hlen : v.length = 0 := by have := cnt_sum_eq_length v; omega
      exact List.eq_nil_of_length_eq_zero hlen
    · rcases img1_q02_cases hL hnil hq0 hq2 with ⟨p, rfl, hp0, hp2⟩ | ⟨p, rfl, hp0, hp2⟩
      · have hz := hS.Z1 p hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
        · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
          simp only [parikh, Prod.mk.injEq] at hpar
          simp [cnt_append, cnt_cons, cnt_nil] at hpar
          have hlt := hD.R2_u1 u p huS1.to_N0 (huS1.has_u1 hL) hp0 hp2 (by omega) (by omega)
          omega
        · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
          simp only [parikh, Prod.mk.injEq] at hpar
          simp [cnt_append, cnt_cons, cnt_nil] at hpar
          have hpar' : parikh u = parikh p := by
            simp only [parikh, Prod.mk.injEq]; omega
          have heq := hD.Eq_N0 u p huN0 hp0 hp2 hpar'
          rw [heq]
      · have hz := hS.Z1 (2 :: p) hp0 hp2
        have hp := parikh_subst1 p; simp only [parikh, M1, Prod.mk.injEq] at hp
        simp [cnt_cons] at hz
        rcases img1_N0_decomp hL hF hv with ⟨u, rfl, _, huS1⟩ | ⟨u, rfl, huN0⟩
        · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
          simp only [parikh, Prod.mk.injEq] at hpar
          simp [cnt_append, cnt_cons, cnt_nil] at hpar
          have hpar' : parikh u = parikh (2 :: p) := by
            simp [parikh, cnt_cons]; omega
          have heq := hD.Eq_N0 u (2 :: p) huS1.to_N0 hp0 hp2 hpar'
          subst heq
          exact False.elim (Forb.N0S1_and_p02_false hL hF huS1 hp0 hp2)
        · have hu := parikh_subst1 u; simp only [parikh, M1, Prod.mk.injEq] at hu
          simp only [parikh, Prod.mk.injEq] at hpar
          simp [cnt_append, cnt_cons, cnt_nil] at hpar
          have hlt := hD.D_N0 u (2 :: p) huN0 ⟨0, 2, by decide, hp0, hp2⟩
            (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
          simp [cnt_cons] at hlt; omega
  · -- Eq_N12
    intro v q _ hq1 hq2 _ hpar
    by_cases hnil : q = []
    · subst hnil
      simp only [parikh, cnt_nil, Prod.mk.injEq] at hpar
      have hlen : v.length = 0 := by have := cnt_sum_eq_length v; omega
      exact List.eq_nil_of_length_eq_zero hlen
    · have h1 : img1 L (q ++ [1]) := by rcases hq1 with h | h <;> exact hL1.drop_left h
      have h2 : img1 L (q ++ [2]) := by rcases hq2 with h | h <;> exact hL1.drop_left h
      exact False.elim (img1_no_p12_of_ne_nil hL hF.c0 hnil h1 h2)

/-! ### Lower-Set Parikh Bound (`LowerBound`) and preservation under `S0` and `S1` -/

lemma pLe_refl (p : ℕ × ℕ × ℕ) : pLe p p := ⟨le_rfl, le_rfl, le_rfl⟩

lemma pLe_trans {p q r : ℕ × ℕ × ℕ} (h1 : pLe p q) (h2 : pLe q r) : pLe p r :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, le_trans h1.2.2 h2.2.2⟩

def pull0 (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  (D.image fun q => (q.2.1, q.1, q.2.2 - q.1)).filter fun p => M0 p ∈ D

lemma mem_pull0 {D : Finset (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ} :
    p ∈ pull0 D ↔ M0 p ∈ D := by
  simp only [pull0, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨⟨M0 p, hp, ?_⟩, hp⟩
    rcases p with ⟨a, b, c⟩
    simp [M0]

lemma pull0_isLower {D : Finset (ℕ × ℕ × ℕ)} (hD : IsLower D) : IsLower (pull0 D) := by
  intro p q hpq hq
  rw [mem_pull0] at hq ⊢
  exact hD _ _ (M0_mono hpq) hq

def pull1 (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  (D.image fun q => (q.1 - q.2.2, q.2.1, q.2.2)).filter fun p => M1 p ∈ D

lemma mem_pull1 {D : Finset (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ} :
    p ∈ pull1 D ↔ M1 p ∈ D := by
  simp only [pull1, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨⟨M1 p, hp, ?_⟩, hp⟩
    rcases p with ⟨a, b, c⟩
    simp [M1]

lemma pull1_isLower {D : Finset (ℕ × ℕ × ℕ)} (hD : IsLower D) : IsLower (pull1 D) := by
  intro p q hpq hq
  rw [mem_pull1] at hq ⊢
  exact hD _ _ (M1_mono hpq) hq

def LowerBound (L : Word → Prop) : Prop :=
  ∀ D : Finset (ℕ × ℕ × ℕ), IsLower D → ∑ w ∈ wordsIn D, mVal L w ≤ 1

lemma LowerBound_img0 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hD : DomInv L)
    (hLB : LowerBound L) : LowerBound (img0 L) := by
  classical
  intro D hDlow
  set D' := pull0 D
  have hD'low : IsLower D' := pull0_isLower hDlow
  set W := wordsIn D'
  -- Step 1: Restrict sum over wordsIn D to subst0 '' W
  have hsum_img : ∑ w ∈ wordsIn D, mVal (img0 L) w = ∑ u ∈ W, mVal (img0 L) (subst0 u) := by
    rw [← Finset.sum_image (f := fun w => mVal (img0 L) w) (g := subst0) (fun _ _ _ _ h => subst0_inj h)]
    symm
    apply Finset.sum_subset
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [mem_wordsIn] at hu ⊢
      rw [parikh_subst0]
      exact mem_pull0.mp hu
    · intro w hw hnot
      by_cases hmem : img0 L w
      · by_cases he : ∃ t, w = t ++ [0]
        · rcases he with ⟨t, rfl⟩
          exact mVal_img0_endsWith0 hL t
        · rcases img0_of_not_endsWith0 hmem he with ⟨u, rfl⟩
          exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
          rw [mem_wordsIn, mem_pull0, ← parikh_subst0]
          exact mem_wordsIn.mp hw
      · exact mVal_eq_zero_of_not_mem hmem
  -- Step 2: Plug in dipole identity and telescope
  set S_in := W.filter fun u => 2 :: u ∈ W
  set bdry := W.filter fun u => 2 :: u ∉ W
  have htele : ∑ u ∈ W, (match u with | 2 :: u' => F0Val L u' | _ => 0) =
      ∑ u' ∈ S_in, F0Val L u' := by
    have hinj : ∀ a ∈ S_in, ∀ b ∈ S_in, (2 :: a : Word) = 2 :: b → a = b :=
      fun _ _ _ _ h => (List.cons.inj h).2
    have himg : ∑ u ∈ S_in.image (fun u' : Word => (2 :: u' : Word)),
        (match u with | 2 :: u' => F0Val L u' | _ => 0) = ∑ u' ∈ S_in, F0Val L u' := by
      rw [Finset.sum_image hinj]
      rfl
    rw [← himg]
    symm
    apply Finset.sum_subset
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      exact (Finset.mem_filter.mp hu').2
    · intro u hu hnot
      cases u with
      | nil => rfl
      | cons a u' =>
        rcases fin3_cases a with rfl | rfl | rfl
        · rfl
        · rfl
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨?_, hu⟩, rfl⟩
          rw [mem_wordsIn] at hu ⊢
          exact hD'low _ _ (by simp [pLe, parikh, cnt_cons]) hu
  have hsplitF : ∑ u ∈ W, F0Val L u = ∑ u ∈ S_in, F0Val L u + ∑ u ∈ bdry, F0Val L u := by
    simpa [S_in, bdry] using (Finset.sum_filter_add_sum_filter_not W (fun u => 2 :: u ∈ W) (F0Val L)).symm
  have hbdry_eq : ∑ w ∈ wordsIn D, mVal (img0 L) w =
      ∑ u ∈ W, mVal L u - ∑ u ∈ bdry, F0Val L u := by
    rw [hsum_img]
    have h1 : ∑ u ∈ W, mVal (img0 L) (subst0 u) =
        (∑ u ∈ W, mVal L u - ∑ u ∈ W, F0Val L u) +
          ∑ u ∈ W, (match u with | 2 :: u' => F0Val L u' | _ => 0) := by
      simp_rw [mVal_img0_subst0 hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, htele, hsplitF]
    ring
  -- Step 3: Keep only negative-F0 boundary elements B0 and cut D'_cut
  set B0 := bdry.filter fun u => F0Val L u < 0
  have hF0_ge : ∑ u ∈ B0, F0Val L u ≤ ∑ u ∈ bdry, F0Val L u := by
    have hsp := (Finset.sum_filter_add_sum_filter_not bdry (fun u => F0Val L u < 0) (F0Val L)).symm
    have hnn : 0 ≤ ∑ u ∈ bdry.filter (fun u => ¬ F0Val L u < 0), F0Val L u := by
      apply Finset.sum_nonneg
      intro u hu
      have := (Finset.mem_filter.mp hu).2
      omega
    linarith
  set D'_cut := D'.filter fun p => ∀ u ∈ B0, ¬ pLe (parikh u) p
  have hcut_low : IsLower D'_cut := by
    intro p q hpq hq
    rcases Finset.mem_filter.mp hq with ⟨hqD', hqno⟩
    exact Finset.mem_filter.mpr ⟨hD'low p q hpq hqD', fun u hu hup => hqno u hu (pLe_trans hup hpq)⟩
  set W_cut := wordsIn D'_cut
  have hW_sub : W_cut ⊆ W := by
    intro w hw
    rw [mem_wordsIn] at hw ⊢
    exact (Finset.mem_filter.mp hw).1
  have hB0_sub : B0 ⊆ W \ W_cut := by
    intro u hu
    have hub : u ∈ bdry := (Finset.mem_filter.mp hu).1
    have huW : u ∈ W := (Finset.mem_filter.mp hub).1
    refine Finset.mem_sdiff.mpr ⟨huW, fun huc => ?_⟩
    exact (Finset.mem_filter.mp (mem_wordsIn.mp huc)).2 u hu (pLe_refl (parikh u))
  have hsum_W : ∑ u ∈ W, mVal L u =
      ∑ u ∈ W_cut, mVal L u + ∑ u ∈ (W \ W_cut) \ B0, mVal L u + ∑ u ∈ B0, mVal L u := by
    have h1 := (Finset.sum_sdiff hW_sub (f := mVal L)).symm
    have h2 := (Finset.sum_sdiff hB0_sub (f := mVal L)).symm
    linarith
  have hcut_le : ∑ u ∈ W_cut, mVal L u ≤ 1 := hLB D'_cut hcut_low
  have hB0_le : ∑ u ∈ B0, (mVal L u - F0Val L u) ≤ 0 := by
    apply Finset.sum_nonpos
    intro u hu
    have hf : F0Val L u < 0 := (Finset.mem_filter.mp hu).2
    have ⟨hm, hf1⟩ := Forb.F0_neg_m_neg hL hF hf
    omega
  have hrem_le : ∑ u ∈ (W \ W_cut) \ B0, mVal L u ≤ 0 := by
    apply Finset.sum_nonpos
    intro w hw
    have hw1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1
    have hwW : w ∈ W := hw1.1
    have hwnot : w ∉ W_cut := hw1.2
    have hex : ∃ u ∈ B0, pLe (parikh u) (parikh w) := by
      by_contra hnone
      push Not at hnone
      apply hwnot
      rw [mem_wordsIn]
      exact Finset.mem_filter.mpr ⟨mem_wordsIn.mp hwW, hnone⟩
    rcases hex with ⟨u, huB0, hle⟩
    by_contra hpos
    push Not at hpos
    have ⟨h1w0, h1w1⟩ := Forb.m_pos_1p0_1p1 hL hF hpos
    have huN12 : N12 L u := F0Val_neg_imp_N12 (Finset.mem_filter.mp huB0).2
    have hR2 : R2 L (1 :: w) := ⟨0, 1, by decide, h1w0, h1w1⟩
    rcases hle with ⟨hle0, hle1, hle2⟩
    simp only [parikh] at hle0 hle1 hle2
    have hlt2 := hD.D_N12 u (1 :: w) huN12 hR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
    simp [cnt_cons] at hlt2
    have h2u_in : 2 :: u ∈ W := by
      rw [mem_wordsIn]
      apply hD'low (parikh (2 :: u)) (parikh w)
      · refine ⟨?_, ?_, ?_⟩ <;> simp [parikh, cnt_cons] <;> omega
      · exact mem_wordsIn.mp hwW
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp huB0).1).2 h2u_in
  rw [hbdry_eq]
  have hsub : ∑ u ∈ B0, mVal L u - ∑ u ∈ B0, F0Val L u = ∑ u ∈ B0, (mVal L u - F0Val L u) := by
    rw [Finset.sum_sub_distrib]
  linarith

lemma LowerBound_img1 {L : Word → Prop} (hL : Basic L) (hF : Forb L) (hS : Struct L)
    (hD : DomInv L) (hLB : LowerBound L) : LowerBound (img1 L) := by
  classical
  intro D hDlow
  set D'' := pull1 D
  have hD''low : IsLower D'' := pull1_isLower hDlow
  set W := wordsIn D''
  -- Step 1: Restrict sum over wordsIn D to subst1 '' W
  have hsum_img : ∑ w ∈ wordsIn D, mVal (img1 L) w = ∑ u ∈ W, mVal (img1 L) (subst1 u) := by
    rw [← Finset.sum_image (f := fun w => mVal (img1 L) w) (g := subst1) (fun _ _ _ _ h => subst1_inj h)]
    symm
    apply Finset.sum_subset
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [mem_wordsIn] at hu ⊢
      rw [parikh_subst1]
      exact mem_pull1.mp hu
    · intro w hw hnot
      by_cases hmem : img1 L w
      · by_cases hst : ∃ t, w = 2 :: t
        · rcases hst with ⟨t, rfl⟩
          exact mVal_img1_startsWith2 hL t
        · rcases img1_of_not_startsWith2 hmem hst with ⟨u, rfl⟩
          exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
          rw [mem_wordsIn, mem_pull1, ← parikh_subst1]
          exact mem_wordsIn.mp hw
      · exact mVal_eq_zero_of_not_mem hmem
  -- Step 2: Plug in dipole identity and telescope
  set S_in := W.filter fun u => u ++ [0] ∈ W
  set bdry := W.filter fun u => u ++ [0] ∉ W
  have htele : ∑ u ∈ W, (match u.reverse with | 0 :: r => F1Val L r.reverse | _ => 0) =
      ∑ u' ∈ S_in, F1Val L u' := by
    have hinj : ∀ a ∈ S_in, ∀ b ∈ S_in, (a ++ [0] : Word) = b ++ [0] → a = b :=
      fun _ _ _ _ h => List.append_inj_left' h rfl
    have himg : ∑ u ∈ S_in.image (fun u' : Word => (u' ++ [0] : Word)),
        (match u.reverse with | 0 :: r => F1Val L r.reverse | _ => 0) = ∑ u' ∈ S_in, F1Val L u' := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro u' _
      simp
    rw [← himg]
    symm
    apply Finset.sum_subset
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      exact (Finset.mem_filter.mp hu').2
    · intro u hu hnot
      cases hrev : u.reverse with
      | nil => rfl
      | cons c r =>
        rcases fin3_cases c with rfl | rfl | rfl
        · exfalso; apply hnot
          have hue : u = r.reverse ++ [0] := by simpa using congrArg List.reverse hrev
          refine Finset.mem_image.mpr ⟨r.reverse, Finset.mem_filter.mpr ⟨?_, by rwa [← hue]⟩, hue.symm⟩
          rw [mem_wordsIn] at hu ⊢
          apply hD''low (parikh r.reverse) (parikh u)
          · rw [hue]; refine ⟨?_, ?_, ?_⟩ <;> simp [parikh, cnt_append, cnt_cons, cnt_nil]
          · exact hu
        · rfl
        · rfl
  have hsplitF : ∑ u ∈ W, F1Val L u = ∑ u ∈ S_in, F1Val L u + ∑ u ∈ bdry, F1Val L u := by
    simpa [S_in, bdry] using (Finset.sum_filter_add_sum_filter_not W (fun u => u ++ [0] ∈ W) (F1Val L)).symm
  have hbdry_eq : ∑ w ∈ wordsIn D, mVal (img1 L) w =
      ∑ u ∈ W, mVal L u - ∑ u ∈ bdry, F1Val L u := by
    rw [hsum_img]
    have h1 : ∑ u ∈ W, mVal (img1 L) (subst1 u) =
        (∑ u ∈ W, mVal L u - ∑ u ∈ W, F1Val L u) +
          ∑ u ∈ W, (match u.reverse with | 0 :: r => F1Val L r.reverse | _ => 0) := by
      simp_rw [mVal_img1_subst1 hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, htele, hsplitF]
    ring
  -- Step 3: Filter to B1 = {u ∈ bdry | F1Val L u < 0}; on bdry \ B1, F1Val L u = 0
  set B1 := bdry.filter fun u => F1Val L u < 0
  have hF1_eq : ∑ u ∈ bdry, F1Val L u = ∑ u ∈ B1, F1Val L u := by
    have hsp := (Finset.sum_filter_add_sum_filter_not bdry (fun u => F1Val L u < 0) (F1Val L)).symm
    have hzero : ∑ u ∈ bdry.filter (fun u => ¬ F1Val L u < 0), F1Val L u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hge := (Finset.mem_filter.mp hu).2
      have hle := Forb.F1_le_zero hL hF u
      omega
    linarith
  rw [hbdry_eq, hF1_eq]
  -- Case split on whether some u0 ∈ B1 has mVal L u0 ≥ 0
  by_cases hposB : ∃ u0 ∈ B1, 0 ≤ mVal L u0
  · rcases hposB with ⟨u0, hu0B1, hm0_ge⟩
    have hdich0 := Forb.F1_neg_dichotomy hL hF (Finset.mem_filter.mp hu0B1).2
    have h0info : mVal L u0 = 0 ∧ L (1 :: u0 ++ [1]) ∧ L (1 :: u0 ++ [2]) ∧ ¬ L (2 :: u0 ++ [2]) ∧
        L (u0 ++ [0]) ∧ L (u0 ++ [1]) ∧ L (u0 ++ [2]) := by
      rcases hdich0 with ⟨hml, _⟩ | hinfo
      · omega
      · exact hinfo
    rcases h0info with ⟨hm0, h1u0_1, h1u0_2, hno2u0_2, hu0_0, hu0_1, hu0_2⟩
    have hu0_rep : u0 = List.replicate u0.length 2 := hS.R3_eq_replicate hu0_0 hu0_1 hu0_2
    -- Uniqueness: every u ∈ B1.erase u0 has mVal L u ≤ -1
    have hB1_other : ∀ u ∈ B1.erase u0, mVal L u ≤ -1 := by
      intro u hu
      have ⟨hne, huB1⟩ := Finset.mem_erase.mp hu
      rcases Forb.F1_neg_dichotomy hL hF (Finset.mem_filter.mp huB1).2 with ⟨hml, _⟩ |
          ⟨_, _, h1u_2, hno2u_2, hu_0, hu_1, hu_2⟩
      · exact hml
      · exfalso
        have hu_rep : u = List.replicate u.length 2 := hS.R3_eq_replicate hu_0 hu_1 hu_2
        by_cases hlt : u0.length < u.length
        · have hsub : 2 :: u0 ++ [2] <:+: 1 :: u ++ [2] := by
            rw [hu0_rep, hu_rep]
            refine ⟨1 :: List.replicate (u.length - u0.length - 1) 2, [], ?_⟩
            have hadd : (u.length - u0.length - 1) + 1 + u0.length = u.length := by omega
            calc ((1 : Letter) :: List.replicate (u.length - u0.length - 1) 2) ++ (2 :: List.replicate u0.length 2 ++ [2]) ++ []
                = (1 : Letter) :: ((List.replicate (u.length - u0.length - 1) 2 ++ [2]) ++ List.replicate u0.length 2) ++ [2] := by
                    simp [List.append_assoc]
              _ = (1 : Letter) :: (List.replicate (u.length - u0.length - 1 + 1 + u0.length) 2) ++ [2] := by
                    simp [List.replicate_add]
              _ = (1 : Letter) :: List.replicate u.length 2 ++ [2] := by rw [hadd]
          exact hno2u0_2 (hL.fact h1u_2 hsub)
        · by_cases hgt : u.length < u0.length
          · have hsub : 2 :: u ++ [2] <:+: 1 :: u0 ++ [2] := by
              rw [hu0_rep, hu_rep]
              refine ⟨1 :: List.replicate (u0.length - u.length - 1) 2, [], ?_⟩
              have hadd : (u0.length - u.length - 1) + 1 + u.length = u0.length := by omega
              calc ((1 : Letter) :: List.replicate (u0.length - u.length - 1) 2) ++ (2 :: List.replicate u.length 2 ++ [2]) ++ []
                  = (1 : Letter) :: ((List.replicate (u0.length - u.length - 1) 2 ++ [2]) ++ List.replicate u.length 2) ++ [2] := by
                      simp [List.append_assoc]
                _ = (1 : Letter) :: (List.replicate (u0.length - u.length - 1 + 1 + u.length) 2) ++ [2] := by
                      simp [List.replicate_add]
                _ = (1 : Letter) :: List.replicate u0.length 2 ++ [2] := by rw [hadd]
            exact hno2u_2 (hL.fact h1u0_2 hsub)
          · have hlen : u.length = u0.length := by omega
            exact hne (by rw [hu_rep, hu0_rep, hlen])
    -- Every w ∈ W has mVal L w ≤ 0
    have hW_nonpos : ∀ w ∈ W, mVal L w ≤ 0 := by
      intro w hw
      by_contra hpos
      push Not at hpos
      have ⟨h1w0, h1w1⟩ := Forb.m_pos_1p0_1p1 hL hF hpos
      have hk := hS.M1 u0.length w (by rwa [← hu0_rep]) (by rwa [← hu0_rep]) h1w0 h1w1
      have hu0_cnt0 : cnt 0 u0 = 0 := by rw [hu0_rep]; simp [cnt, List.count_replicate]
      have hu0_cnt1 : cnt 1 u0 = 0 := by rw [hu0_rep]; simp [cnt, List.count_replicate]
      have hu0_cnt2 : cnt 2 u0 = u0.length := by rw [hu0_rep]; simp [cnt]
      have hu0_0_in : u0 ++ [0] ∈ W := by
        rw [mem_wordsIn, mem_pull1]
        apply hDlow (M1 (parikh (u0 ++ [0]))) (M1 (parikh w))
        · refine ⟨?_, ?_, ?_⟩ <;> simp [M1, parikh, cnt_append, cnt_cons, cnt_nil, hu0_cnt0, hu0_cnt1, hu0_cnt2] <;> omega
        · exact mem_pull1.mp (mem_wordsIn.mp hw)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu0B1).1).2 hu0_0_in
    have hB1_sub_W : B1 ⊆ W := fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    have hsum_W : ∑ u ∈ W, mVal L u = ∑ u ∈ W \ B1, mVal L u + ∑ u ∈ B1, mVal L u :=
      (Finset.sum_sdiff hB1_sub_W).symm
    have hsum_diff : ∑ u ∈ B1, mVal L u - ∑ u ∈ B1, F1Val L u =
        (mVal L u0 - F1Val L u0) + ∑ u ∈ B1.erase u0, (mVal L u - F1Val L u) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hu0B1]
    have hF1_u0 : F1Val L u0 = -1 := Forb.F1_neg_eq_neg_one hL hF (Finset.mem_filter.mp hu0B1).2
    have hsum_other : ∑ u ∈ B1.erase u0, (mVal L u - F1Val L u) ≤ 0 := by
      apply Finset.sum_nonpos
      intro u hu
      have hm := hB1_other u hu
      have hf := Forb.F1_neg_eq_neg_one hL hF (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
      omega
    have hsum_rem : ∑ u ∈ W \ B1, mVal L u ≤ 0 :=
      Finset.sum_nonpos fun w hw => hW_nonpos w (Finset.mem_sdiff.mp hw).1
    linarith
  · -- Case 2: Every u ∈ B1 has mVal L u ≤ -1; cut D''_cut
    push Not at hposB
    set D''_cut := D''.filter fun p => ∀ u ∈ B1, ¬ pLe (parikh u) p
    have hcut_low : IsLower D''_cut := by
      intro p q hpq hq
      rcases Finset.mem_filter.mp hq with ⟨hqD'', hqno⟩
      exact Finset.mem_filter.mpr ⟨hD''low p q hpq hqD'', fun u hu hup => hqno u hu (pLe_trans hup hpq)⟩
    set W_cut := wordsIn D''_cut
    have hW_sub : W_cut ⊆ W := by
      intro w hw
      rw [mem_wordsIn] at hw ⊢
      exact (Finset.mem_filter.mp hw).1
    have hB1_sub : B1 ⊆ W \ W_cut := by
      intro u hu
      have hub : u ∈ bdry := (Finset.mem_filter.mp hu).1
      have huW : u ∈ W := (Finset.mem_filter.mp hub).1
      refine Finset.mem_sdiff.mpr ⟨huW, fun huc => ?_⟩
      exact (Finset.mem_filter.mp (mem_wordsIn.mp huc)).2 u hu (pLe_refl (parikh u))
    have hsum_W : ∑ u ∈ W, mVal L u =
        ∑ u ∈ W_cut, mVal L u + ∑ u ∈ (W \ W_cut) \ B1, mVal L u + ∑ u ∈ B1, mVal L u := by
      have h1 := (Finset.sum_sdiff hW_sub (f := mVal L)).symm
      have h2 := (Finset.sum_sdiff hB1_sub (f := mVal L)).symm
      linarith
    have hcut_le : ∑ u ∈ W_cut, mVal L u ≤ 1 := hLB D''_cut hcut_low
    have hB1_le : ∑ u ∈ B1, (mVal L u - F1Val L u) ≤ 0 := by
      apply Finset.sum_nonpos
      intro u hu
      have hm : mVal L u < 0 := hposB u hu
      have hf := Forb.F1_neg_eq_neg_one hL hF (Finset.mem_filter.mp hu).2
      omega
    have hrem_le : ∑ u ∈ (W \ W_cut) \ B1, mVal L u ≤ 0 := by
      apply Finset.sum_nonpos
      intro w hw
      have hw1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1
      have hwW : w ∈ W := hw1.1
      have hwnot : w ∉ W_cut := hw1.2
      have hex : ∃ u ∈ B1, pLe (parikh u) (parikh w) := by
        by_contra hnone
        push Not at hnone
        apply hwnot
        rw [mem_wordsIn]
        exact Finset.mem_filter.mpr ⟨mem_wordsIn.mp hwW, hnone⟩
      rcases hex with ⟨u, huB1, hle⟩
      by_contra hpos
      push Not at hpos
      have ⟨h1w0, h1w1⟩ := Forb.m_pos_1p0_1p1 hL hF hpos
      have hu_neg : mVal L u < 0 := hposB u huB1
      have huN12 : N12 L u := by
        rcases Forb.F1_neg_dichotomy hL hF (Finset.mem_filter.mp huB1).2 with ⟨_, hN12 | hB02⟩ | ⟨hm0, _⟩
        · exact hN12
        · exact False.elim (hS.S1_1 u w hB02 h1w1 (Or.inl h1w0))
        · omega
      have hR2 : R2 L (1 :: w) := ⟨0, 1, by decide, h1w0, h1w1⟩
      rcases hle with ⟨hle0, hle1, hle2⟩
      simp only [parikh] at hle0 hle1 hle2
      have hlt2 := hD.D_N12 u (1 :: w) huN12 hR2 (by simp [cnt_cons]; omega) (by simp [cnt_cons]; omega)
      simp [cnt_cons] at hlt2
      have hu0_in : u ++ [0] ∈ W := by
        rw [mem_wordsIn, mem_pull1]
        apply hDlow (M1 (parikh (u ++ [0]))) (M1 (parikh w))
        · refine ⟨?_, ?_, ?_⟩ <;> simp [M1, parikh, cnt_append, cnt_cons, cnt_nil] <;> omega
        · exact mem_pull1.mp (mem_wordsIn.mp hwW)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp huB1).1).2 hu0_in
    have hsub : ∑ u ∈ B1, mVal L u - ∑ u ∈ B1, F1Val L u = ∑ u ∈ B1, (mVal L u - F1Val L u) := by
      rw [Finset.sum_sub_distrib]
    linarith

/-! ### Base periodic language `L_base` (0, 2, 1, 2, ...) -/

def baseChar (n : ℕ) : Letter :=
  match n % 4 with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 2

lemma baseChar_mod (n : ℕ) : baseChar (n % 4) = baseChar n := by
  simp [baseChar]

lemma baseChar_add_four (n : ℕ) : baseChar (n + 4) = baseChar n := by
  simp [baseChar]

lemma list_getElem_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2) (i : ℕ) (h1 : i < l1.length) :
    l1[i] = l2[i]'(h ▸ h1) := by
  subst h; rfl

def baseSlice (off len : ℕ) : Word :=
  List.ofFn fun i : Fin len => baseChar (off + i.val)

lemma baseSlice_length (off len : ℕ) : (baseSlice off len).length = len := by
  simp [baseSlice]

lemma baseSlice_mod (off len : ℕ) : baseSlice (off % 4) len = baseSlice off len := by
  apply List.ext_getElem
  · simp [baseSlice]
  · intro i h1 h2
    simp only [baseSlice, List.getElem_ofFn]
    have hmod : (off % 4 + i) % 4 = (off + i) % 4 := by omega
    simp [baseChar, hmod]

lemma baseSlice_getElem (off len i : ℕ) (hi : i < (baseSlice off len).length) :
    (baseSlice off len)[i] = baseChar (off + i) := by
  simp [baseSlice]

def L_base (w : Word) : Prop :=
  ∃ off : Fin 4, w = baseSlice off.val w.length

instance : DecidablePred L_base := fun w =>
  inferInstanceAs (Decidable (∃ off : Fin 4, w = baseSlice off.val w.length))

lemma L_base_Basic : Basic L_base := by
  refine { fact := ?_, left_ext := ?_, right_ext := ?_, has0 := ?_, has1 := ?_, has2 := ?_, has02 := ?_ }
  · rintro u v ⟨off, hv⟩ ⟨x, y, hxy⟩
    refine ⟨⟨(off.val + x.length) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    apply List.ext_getElem
    · simp [baseSlice]
    · intro i h1 h2
      have hlen_v : v.length = x.length + u.length + y.length := by
        rw [← hxy]; simp [List.length_append]; omega
      have hidx : x.length + i < v.length := by omega
      have hv_i : v[x.length + i] = u[i] := by
        have := list_getElem_eq hxy.symm (x.length + i) hidx
        simpa [List.getElem_append_right, List.getElem_append_left, h1] using this
      rw [← hv_i]
      have hv_eq := list_getElem_eq hv (x.length + i) hidx
      rw [hv_eq, baseSlice_getElem, baseSlice_getElem]
      have hmod : ((off.val + x.length) % 4 + i) % 4 = (off.val + (x.length + i)) % 4 := by omega
      simp [baseChar, hmod]
  · rintro w ⟨off, hw⟩
    refine ⟨baseChar (off.val + 3), ⟨(off.val + 3) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    apply List.ext_getElem
    · simp [baseSlice]
    · intro i h1 h2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, baseSlice_getElem, Nat.add_zero]
        rw [baseChar_mod]
      | succ j =>
        have hj : j < w.length := by simpa using h1
        simp only [List.getElem_cons_succ, baseSlice_getElem]
        have hw_j := list_getElem_eq hw j hj
        rw [hw_j, baseSlice_getElem]
        have hmod : (off.val + j) % 4 = ((off.val + 3) % 4 + (j + 1)) % 4 := by omega
        simp [baseChar, hmod]
  · rintro w ⟨off, hw⟩
    refine ⟨baseChar (off.val + w.length), off, ?_⟩
    apply List.ext_getElem
    · simp [baseSlice]
    · intro i h1 h2
      by_cases hi : i < w.length
      · simp only [List.getElem_append_left hi, baseSlice_getElem]
        have hw_i := list_getElem_eq hw i hi
        rw [hw_i, baseSlice_getElem]
      · have hie : i = w.length := by simp at h1; omega
        subst hie
        simp [baseSlice_getElem]
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

lemma L_base_unique_left {a b : Letter} {u : Word} (ha : L_base (a :: u)) (hb : L_base (b :: u))
    (hne : a ≠ b) : u = [] ∨ u = [2] := by
  rcases ha with ⟨off1, h1⟩
  rcases hb with ⟨off2, h2⟩
  cases u with
  | nil => exact Or.inl rfl
  | cons c1 t =>
    cases t with
    | nil =>
      right
      have h10 := list_getElem_eq h1 0 (by simp)
      have h20 := list_getElem_eq h2 0 (by simp)
      have h11 := list_getElem_eq h1 1 (by simp)
      have h21 := list_getElem_eq h2 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, baseSlice_getElem] at h10 h20 h11 h21
      fin_cases off1 <;> fin_cases off2 <;> simp [baseChar] at h10 h20 h11 h21
      all_goals first | exact absurd (h10.trans h20.symm) hne | exact absurd (h11.symm.trans h21) (by decide) | (rw [h11])
    | cons c2 t' =>
      exfalso
      have h10 := list_getElem_eq h1 0 (by simp)
      have h20 := list_getElem_eq h2 0 (by simp)
      have h11 := list_getElem_eq h1 1 (by simp)
      have h21 := list_getElem_eq h2 1 (by simp)
      have h12 := list_getElem_eq h1 2 (by simp)
      have h22 := list_getElem_eq h2 2 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, baseSlice_getElem] at h10 h20 h11 h21 h12 h22
      fin_cases off1 <;> fin_cases off2 <;> simp [baseChar] at h10 h20 h11 h21 h12 h22
      all_goals first | exact absurd (h10.trans h20.symm) hne | exact absurd (h11.symm.trans h21) (by decide) | exact absurd (h12.symm.trans h22) (by decide)

lemma L_base_unique_right {a b : Letter} {p : Word} (ha : L_base (p ++ [a])) (hb : L_base (p ++ [b]))
    (hne : a ≠ b) : p = [] ∨ p = [2] := by
  rcases ha with ⟨off1, h1⟩
  rcases hb with ⟨off2, h2⟩
  cases p using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton q c1 =>
    cases q using List.reverseRecOn with
    | nil =>
      right
      have h10 := list_getElem_eq h1 0 (by simp)
      have h20 := list_getElem_eq h2 0 (by simp)
      have h11 := list_getElem_eq h1 1 (by simp)
      have h21 := list_getElem_eq h2 1 (by simp)
      simp only [List.nil_append, List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ,
        baseSlice_getElem] at h10 h20 h11 h21
      simp only [List.nil_append]
      fin_cases off1 <;> fin_cases off2 <;> simp [baseChar] at h10 h20 h11 h21
      all_goals first | exact absurd (h11.trans h21.symm) hne | exact absurd (h10.symm.trans h20) (by decide) | (rw [h10])
    | append_singleton q' c2 =>
      exfalso
      set k := q'.length
      have h1k := list_getElem_eq h1 k (by simp [k])
      have h2k := list_getElem_eq h2 k (by simp [k])
      have h1k1 := list_getElem_eq h1 (k + 1) (by simp [k])
      have h2k1 := list_getElem_eq h2 (k + 1) (by simp [k])
      have h1k2 := list_getElem_eq h1 (k + 2) (by simp [k])
      have h2k2 := list_getElem_eq h2 (k + 2) (by simp [k])
      have hc2_1 : ((q' ++ [c2]) ++ [c1] ++ [a])[k]'(by simp [k]) = c2 := by
        simp [k, List.append_assoc]
      have hc2_2 : ((q' ++ [c2]) ++ [c1] ++ [b])[k]'(by simp [k]) = c2 := by
        simp [k, List.append_assoc]
      have hc1_1 : ((q' ++ [c2]) ++ [c1] ++ [a])[k + 1]'(by simp [k]) = c1 := by
        simp [k, List.append_assoc]
      have hc1_2 : ((q' ++ [c2]) ++ [c1] ++ [b])[k + 1]'(by simp [k]) = c1 := by
        simp [k, List.append_assoc]
      have ha_1 : ((q' ++ [c2]) ++ [c1] ++ [a])[k + 2]'(by simp [k]) = a := by
        simp [k, List.append_assoc]
      have hb_2 : ((q' ++ [c2]) ++ [c1] ++ [b])[k + 2]'(by simp [k]) = b := by
        simp [k, List.append_assoc]
      rw [hc2_1, baseSlice_getElem] at h1k
      rw [hc2_2, baseSlice_getElem] at h2k
      rw [hc1_1, baseSlice_getElem] at h1k1
      rw [hc1_2, baseSlice_getElem] at h2k1
      rw [ha_1, baseSlice_getElem] at h1k2
      rw [hb_2, baseSlice_getElem] at h2k2
      obtain ⟨r1, hr1v⟩ : ∃ r1 : Fin 4, r1.val = (off1.val + k) % 4 := ⟨⟨_, Nat.mod_lt _ (by decide)⟩, rfl⟩
      obtain ⟨r2, hr2v⟩ : ∃ r2 : Fin 4, r2.val = (off2.val + k) % 4 := ⟨⟨_, Nat.mod_lt _ (by decide)⟩, rfl⟩
      have hr10 : baseChar (off1.val + k) = baseChar r1.val := by rw [hr1v, baseChar_mod]
      have hr20 : baseChar (off2.val + k) = baseChar r2.val := by rw [hr2v, baseChar_mod]
      have hr11 : baseChar (off1.val + (k + 1)) = baseChar (r1.val + 1) := by
        have hm : (off1.val + (k + 1)) % 4 = (r1.val + 1) % 4 := by omega
        simp [baseChar, hm]
      have hr21 : baseChar (off2.val + (k + 1)) = baseChar (r2.val + 1) := by
        have hm : (off2.val + (k + 1)) % 4 = (r2.val + 1) % 4 := by omega
        simp [baseChar, hm]
      have hr12 : baseChar (off1.val + (k + 2)) = baseChar (r1.val + 2) := by
        have hm : (off1.val + (k + 2)) % 4 = (r1.val + 2) % 4 := by omega
        simp [baseChar, hm]
      have hr22 : baseChar (off2.val + (k + 2)) = baseChar (r2.val + 2) := by
        have hm : (off2.val + (k + 2)) % 4 = (r2.val + 2) % 4 := by omega
        simp [baseChar, hm]
      rw [hr10] at h1k; rw [hr20] at h2k
      rw [hr11] at h1k1; rw [hr21] at h2k1
      rw [hr12] at h1k2; rw [hr22] at h2k2
      clear hr1v hr2v hr10 hr20 hr11 hr21 hr12 hr22
      fin_cases r1 <;> fin_cases r2 <;> simp [baseChar] at h1k h2k h1k1 h2k1 h1k2 h2k2
      all_goals first | exact absurd (h1k2.trans h2k2.symm) hne | exact absurd (h1k.symm.trans h2k) (by decide) | exact absurd (h1k1.symm.trans h2k1) (by decide)

lemma L_base_Forb : Forb L_base := by
  have hB := L_base_Basic
  refine
    { c0 := by decide
      c1 := ?_
      c3 := ?_
      no00_12 := ?_
      no11_22 := ?_
      d0 := ?_
      d1 := ?_
      c6 := ?_
      c6s := ?_
      c7 := ?_
      c7p := ?_
      e1 := ?_
      e1p := ?_
      e2 := ?_
      e2p := ?_ }
  · rintro v ⟨h01, h2⟩
    rcases L_base_unique_left (hB.drop_right (w := 0 :: v) h01) h2 (by decide) with rfl | rfl <;>
      revert h01 h2 <;> decide
  · rintro v ⟨h10, h12 | h22⟩
    · rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h10) (hB.drop_left h12) (by decide) with rfl | rfl <;>
        revert h10 h12 <;> decide
    · rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h10) (hB.drop_left h22) (by decide) with rfl | rfl <;>
        revert h10 h22 <;> decide
  · rintro v ⟨h00, h12 | h22⟩
    · rcases L_base_unique_left (hB.drop_right (w := 0 :: v) h00) (hB.drop_right (w := 1 :: v) h12) (by decide) with rfl | rfl <;>
        revert h00 h12 <;> decide
    · rcases L_base_unique_left (hB.drop_right (w := 0 :: v) h00) (hB.drop_right (w := 2 :: v) h22) (by decide) with rfl | rfl <;>
        revert h00 h22 <;> decide
  · rintro v ⟨h11, h22⟩
    rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h11) (hB.drop_right (w := 2 :: v) h22) (by decide) with rfl | rfl <;>
      revert h11 h22 <;> decide
  · rintro v ⟨h01, h02⟩
    rcases L_base_unique_right (p := 0 :: v) h01 h02 (by decide) with h | h <;> simp at h
  · rintro v ⟨h10, h12⟩
    rcases L_base_unique_right (p := 1 :: v) h10 h12 (by decide) with h | h <;> simp at h
  · rintro v ⟨h01, h12⟩
    rcases L_base_unique_left (hB.drop_right (w := 0 :: v) h01) (hB.drop_right (w := 1 :: v) h12) (by decide) with rfl | rfl <;>
      revert h01 h12 <;> decide
  · rintro v ⟨h10, h22⟩
    rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h10) (hB.drop_right (w := 2 :: v) h22) (by decide) with rfl | rfl <;>
      revert h10 h22 <;> decide
  · intro v h00 h02 _
    rcases L_base_unique_right (p := 0 :: v) h00 h02 (by decide) with h | h <;> simp at h
  · intro v h11 h12 _
    rcases L_base_unique_right (p := 1 :: v) h11 h12 (by decide) with h | h <;> simp at h
  · intro v h02 h20
    rcases L_base_unique_left (hB.drop_right (w := 0 :: v) h02) (hB.drop_right (w := 2 :: v) h20) (by decide) with rfl | rfl
    · right; decide
    · exfalso; revert h02; decide
  · intro v h12 h121
    rcases h121 with h121 | h221
    · rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h12)
        (hB.drop_left (hB.drop_right (w := 1 :: 2 :: v) h121)) (by decide) with rfl | rfl <;>
        (exfalso; revert h12 h121; decide)
    · rcases L_base_unique_left (hB.drop_right (w := 1 :: v) h12)
        (hB.drop_left (hB.drop_right (w := 2 :: 2 :: v) h221)) (by decide) with rfl | rfl <;>
        (exfalso; revert h12 h221; decide)
  · intro v _ h10 h11
    rcases L_base_unique_right (p := 1 :: v) h10 h11 (by decide) with h | h <;> simp at h
  · intro v _ h020 h021
    rcases L_base_unique_right (p := 0 :: 2 :: v) h020 h021 (by decide) with h | h <;> simp at h

lemma L_base_Struct : Struct L_base := by
  refine { Z1 := ?_, Z0 := ?_, M1 := ?_, M0 := ?_, S1_1 := ?_, S1_0 := ?_ }
  · intro p h0 h2
    rcases L_base_unique_right h0 h2 (by decide) with rfl | rfl <;> decide
  · intro p h1 h2
    rcases L_base_unique_right h1 h2 (by decide) with rfl | rfl <;> decide
  · intro k p _ _ h10 h11
    rcases L_base_unique_right (p := 1 :: p) h10 h11 (by decide) with h | h <;> simp at h
  · intro k p _ _ h00 h01
    rcases L_base_unique_right (p := 0 :: p) h00 h01 (by decide) with h | h <;> simp at h
  · intro u p _ h11 h102
    rcases h102 with h10 | h12
    · rcases L_base_unique_right (p := 1 :: p) h11 h10 (by decide) with h | h <;> simp at h
    · rcases L_base_unique_right (p := 1 :: p) h11 h12 (by decide) with h | h <;> simp at h
  · intro u p _ h00 h012
    rcases h012 with h01 | h02
    · rcases L_base_unique_right (p := 0 :: p) h00 h01 (by decide) with h | h <;> simp at h
    · rcases L_base_unique_right (p := 0 :: p) h00 h02 (by decide) with h | h <;> simp at h

lemma L_base_N0_eq {u : Word} (hu : N0 L_base u) : u = [2] := by
  have hu2 : u = [] ∨ u = [2] := by
    rcases hu.2.1 with h1 | h2
    · exact L_base_unique_left hu.1 h1 (by decide)
    · exact L_base_unique_left hu.1 h2 (by decide)
  rcases hu2 with rfl | rfl
  · exfalso; exact hu.2.2 2 ⟨by decide, Or.inl (by decide)⟩
  · rfl

lemma L_base_N12_eq {u : Word} (hu : N12 L_base u) : u = [] := by
  rcases L_base_unique_left hu.1 hu.2.1 (by decide) with rfl | rfl
  · rfl
  · exfalso; exact absurd hu.2.1 (by decide)

lemma L_base_DomInv : DomInv L_base := by
  have hB := L_base_Basic
  refine { D_L2 := ?_, D_N12 := ?_, D_N0 := ?_, R1 := ?_, R1_ext := ?_, R3 := ?_, R2_u1 := ?_, Eq_N0 := ?_, Eq_N12 := ?_ }
  · intro u p hu hp h0 _
    rcases hp with ⟨b1, b2, hne, hb1, hb2⟩
    rcases L_base_unique_right hb1 hb2 hne with rfl | rfl <;> simp [cnt] at h0
  · intro u p _ hp _ h1
    rcases hp with ⟨b1, b2, hne, hb1, hb2⟩
    rcases L_base_unique_right hb1 hb2 hne with rfl | rfl <;> simp [cnt] at h1
  · intro u p _ hp h0 _
    rcases hp with ⟨b1, b2, hne, hb1, hb2⟩
    rcases L_base_unique_right hb1 hb2 hne with rfl | rfl <;> simp [cnt] at h0
  · intro u p hu hp0 hp2 _ _
    have hue := L_base_N0_eq hu; subst hue
    rcases L_base_unique_right hp0 hp2 (by decide) with rfl | rfl <;> decide
  · intro u p hu h2p0 h1p2 _ _
    have hue := L_base_N0_eq hu; subst hue
    rcases L_base_unique_left (hB.drop_right (w := 2 :: p) h2p0) (hB.drop_right (w := 1 :: p) h1p2) (by decide) with rfl | rfl
    · decide
    · exfalso; revert h2p0; decide
  · intro u p hu hp1 hp2 _ _
    have hue := L_base_N12_eq hu; subst hue
    rcases L_base_unique_right hp1 hp2 (by decide) with rfl | rfl
    · decide
    · exfalso; revert hp2; decide
  · intro u p hu _ _ _ _ hlt
    have hue := L_base_N0_eq hu; subst hue
    simp [cnt] at hlt
  · intro u p hu hp0 hp2 hpar
    have hue := L_base_N0_eq hu; subst hue
    rcases L_base_unique_right hp0 hp2 (by decide) with rfl | rfl
    · exfalso; simp [parikh, cnt] at hpar
    · rfl
  · intro u p hu _ _ _ hpar
    have hue := L_base_N12_eq hu; subst hue
    simp only [parikh, cnt_nil, Prod.mk.injEq] at hpar
    have hlen : p.length = 0 := by have := cnt_sum_eq_length p; omega
    exact (List.eq_nil_of_length_eq_zero hlen).symm

lemma L_base_mVal_nonpos (w : Word) : mVal L_base w ≤ 0 := by
  classical
  have hB := L_base_Basic
  by_cases hw : L_base w
  · by_cases hnil : w = []
    · subst hnil
      have hL : (Lset L_base []).card = 3 := by
        rw [Lset, card_filter_fin3]
        simp only [show L_base [0] ↔ True by decide, show L_base [1] ↔ True by decide,
          show L_base [2] ↔ True by decide, ↓reduceIte]
      have hR : (Rset L_base []).card = 3 := by
        rw [Rset, card_filter_fin3]
        simp only [List.nil_append, show L_base [0] ↔ True by decide, show L_base [1] ↔ True by decide,
          show L_base [2] ↔ True by decide, ↓reduceIte]
      have hBcard : (Bset L_base []).card = 4 := by
        rw [card_Bset_eq_sum_Rset_three hB []]
        simp only [Rset, card_filter_fin3, List.cons_append, List.nil_append,
          show L_base [0, 0] ↔ False by decide, show L_base [0, 1] ↔ False by decide,
          show L_base [0, 2] ↔ True by decide, show L_base [1, 0] ↔ False by decide,
          show L_base [1, 1] ↔ False by decide, show L_base [1, 2] ↔ True by decide,
          show L_base [2, 0] ↔ True by decide, show L_base [2, 1] ↔ True by decide,
          show L_base [2, 2] ↔ False by decide, ↓reduceIte]
      simp [mVal, hw, hL, hR, hBcard]
    · by_cases h2 : w = [2]
      · subst h2
        have hL : (Lset L_base [2]).card = 2 := by
          rw [Lset, card_filter_fin3]
          simp only [show L_base [0, 2] ↔ True by decide, show L_base [1, 2] ↔ True by decide,
            show L_base [2, 2] ↔ False by decide, ↓reduceIte]
        have hR : (Rset L_base [2]).card = 2 := by
          rw [Rset, card_filter_fin3]
          simp only [List.cons_append, List.nil_append, show L_base [2, 0] ↔ True by decide,
            show L_base [2, 1] ↔ True by decide, show L_base [2, 2] ↔ False by decide, ↓reduceIte]
        have hBcard : (Bset L_base [2]).card = 2 := by
          rw [card_Bset_eq_sum_Rset_three hB [2]]
          simp only [Rset, card_filter_fin3, List.cons_append, List.nil_append,
            show L_base [0, 2, 0] ↔ False by decide, show L_base [0, 2, 1] ↔ True by decide,
            show L_base [0, 2, 2] ↔ False by decide, show L_base [1, 2, 0] ↔ True by decide,
            show L_base [1, 2, 1] ↔ False by decide, show L_base [1, 2, 2] ↔ False by decide,
            show L_base [2, 2, 0] ↔ False by decide, show L_base [2, 2, 1] ↔ False by decide,
            show L_base [2, 2, 2] ↔ False by decide, ↓reduceIte]
        simp [mVal, hw, hL, hR, hBcard]
      · rcases hB.left_ext hw with ⟨a, ha⟩
        have hLset : Lset L_base w = {a} := by
          ext c
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hc
            by_contra hne
            rcases L_base_unique_left hc ha hne with rfl | rfl
            · exact hnil rfl
            · exact h2 rfl
          · rintro rfl; exact ha
        have h0 := mVal_eq_zero_of_card_Lset_eq_one hB hw (by simp [hLset])
        omega
  · rw [mVal_eq_zero_of_not_mem hw]

lemma L_base_LowerBound : LowerBound L_base := by
  intro D _
  have hle : ∑ w ∈ wordsIn D, mVal L_base w ≤ 0 :=
    Finset.sum_nonpos fun w _ => L_base_mVal_nonpos w
  omega

/-! ### Full invariant induction on finite directive prefixes -/

def langAt : List Bool → Word → Prop
  | [] => L_base
  | false :: bs => img0 (langAt bs)
  | true :: bs => img1 (langAt bs)

structure AllInv (L : Word → Prop) : Prop where
  basic : Basic L
  forb : Forb L
  str : Struct L
  dom : DomInv L
  lb : LowerBound L

lemma langAt_AllInv (bs : List Bool) : AllInv (langAt bs) := by
  induction bs with
  | nil =>
    exact ⟨L_base_Basic, L_base_Forb, L_base_Struct, L_base_DomInv, L_base_LowerBound⟩
  | cons b bs ih =>
    cases b
    · exact ⟨img0_basic ih.basic, Forb_img0 ih.basic ih.forb,
        Struct_img0 ih.basic ih.forb ih.str, DomInv_img0 ih.basic ih.forb ih.str ih.dom,
        LowerBound_img0 ih.basic ih.forb ih.dom ih.lb⟩
    · exact ⟨img1_basic ih.basic, Forb_img1 ih.basic ih.forb,
        Struct_img1 ih.basic ih.forb ih.str, DomInv_img1 ih.basic ih.forb ih.str ih.dom,
        LowerBound_img1 ih.basic ih.forb ih.str ih.dom ih.lb⟩

/-! ### Cassaigne second-difference identity and `p(n) ≤ 3n` -/

open Classical in
noncomputable def pCnt (L : Word → Prop) (n : ℕ) : ℕ :=
  ((wordsOfLen n).filter L).card

open Classical in
lemma pCnt_zero {L : Word → Prop} (hL : Basic L) : pCnt L 0 = 1 := by
  have hfilt : (wordsOfLen 0).filter L = {[]} := by
    ext w
    simp only [Finset.mem_filter, wordsOfLen, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hL.has_nil
  rw [pCnt, hfilt, Finset.card_singleton]

open Classical in
lemma pCnt_one {L : Word → Prop} (hL : Basic L) : pCnt L 1 = 3 := by
  have hfilt : (wordsOfLen 1).filter L = {[0], [1], [2]} := by
    ext w
    simp only [Finset.mem_filter, mem_wordsOfLen, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩
      cases w with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil =>
          rcases fin3_cases a with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        | cons _ _ => simp at hlen
    · rintro (rfl | rfl | rfl)
      · exact ⟨rfl, hL.has0⟩
      · exact ⟨rfl, hL.has1⟩
      · exact ⟨rfl, hL.has2⟩
  simp [pCnt, hfilt]

open Classical in
lemma sum_card_Lset {L : Word → Prop} (hL : Basic L) (k : ℕ) :
    ∑ w ∈ (wordsOfLen k).filter L, (Lset L w).card = pCnt L (k + 1) := by
  rw [pCnt]
  have hsigma : ∑ w ∈ (wordsOfLen k).filter L, (Lset L w).card =
      (((wordsOfLen k).filter L).sigma (Lset L)).card := (Finset.card_sigma _ _).symm
  rw [hsigma]
  refine Finset.card_bij (fun p _ => p.2 :: p.1) ?_ ?_ ?_
  · rintro ⟨w, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Lset, Finset.mem_univ, true_and] at h ⊢
    exact ⟨by simp [h.1.1], h.2⟩
  · rintro ⟨w1, a1⟩ _ ⟨w2, a2⟩ _ heq
    have h1 := List.cons.inj heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨h1.2, h1.1⟩
  · intro v hv
    simp only [Finset.mem_filter, mem_wordsOfLen] at hv
    cases v with
    | nil => simp at hv
    | cons a w =>
      refine ⟨⟨w, a⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Lset, Finset.mem_univ, true_and]
      exact ⟨⟨by simpa using hv.1, hL.drop_left hv.2⟩, hv.2⟩

open Classical in
lemma sum_card_Rset {L : Word → Prop} (hL : Basic L) (k : ℕ) :
    ∑ w ∈ (wordsOfLen k).filter L, (Rset L w).card = pCnt L (k + 1) := by
  rw [pCnt]
  have hsigma : ∑ w ∈ (wordsOfLen k).filter L, (Rset L w).card =
      (((wordsOfLen k).filter L).sigma (Rset L)).card := (Finset.card_sigma _ _).symm
  rw [hsigma]
  refine Finset.card_bij (fun p _ => p.1 ++ [p.2]) ?_ ?_ ?_
  · rintro ⟨w, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Rset, Finset.mem_univ, true_and] at h ⊢
    exact ⟨by simp [h.1.1], h.2⟩
  · rintro ⟨w1, b1⟩ _ ⟨w2, b2⟩ _ heq
    have h1 := List.append_inj' heq rfl
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨h1.1, (List.cons.inj h1.2).1⟩
  · intro v hv
    simp only [Finset.mem_filter, mem_wordsOfLen] at hv
    cases v using List.reverseRecOn with
    | nil => simp at hv
    | append_singleton w b =>
      refine ⟨⟨w, b⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Rset, Finset.mem_univ, true_and]
      exact ⟨⟨by simpa using hv.1, hL.drop_right hv.2⟩, hv.2⟩

open Classical in
lemma sum_card_Bset {L : Word → Prop} (hL : Basic L) (k : ℕ) :
    ∑ w ∈ (wordsOfLen k).filter L, (Bset L w).card = pCnt L (k + 2) := by
  rw [pCnt]
  have hsigma : ∑ w ∈ (wordsOfLen k).filter L, (Bset L w).card =
      (((wordsOfLen k).filter L).sigma (Bset L)).card := (Finset.card_sigma _ _).symm
  rw [hsigma]
  refine Finset.card_bij (fun p _ => p.2.1 :: p.1 ++ [p.2.2]) ?_ ?_ ?_
  · rintro ⟨w, a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Bset, Finset.mem_univ, true_and] at h ⊢
    exact ⟨by simp [h.1.1], h.2⟩
  · rintro ⟨w1, a1, b1⟩ _ ⟨w2, a2, b2⟩ _ heq
    have hc := List.cons.inj heq
    have ha := List.append_inj' hc.2 rfl
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq]
    exact ⟨ha.1, hc.1, (List.cons.inj ha.2).1⟩
  · intro v hv
    simp only [Finset.mem_filter, mem_wordsOfLen] at hv
    cases v with
    | nil => simp at hv
    | cons a v' =>
      cases v' using List.reverseRecOn with
      | nil => simp at hv
      | append_singleton w b =>
        refine ⟨⟨w, a, b⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_wordsOfLen, Bset, Finset.mem_univ, true_and]
        have hlen : w.length = k := by simp at hv; omega
        exact ⟨⟨hlen, hL.drop_both (a := a) (b := b) hv.2⟩, hv.2⟩

lemma pCnt_second_diff {L : Word → Prop} (hL : Basic L) (k : ℕ) :
    (pCnt L (k + 2) : ℤ) - 2 * pCnt L (k + 1) + pCnt L k =
      ∑ w ∈ wordsOfLen k, mVal L w := by
  classical
  have hfilt : ∑ w ∈ wordsOfLen k, mVal L w = ∑ w ∈ (wordsOfLen k).filter L, mVal L w := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w hw hnot
    have hn : ¬ L w := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
    exact mVal_eq_zero_of_not_mem hn
  rw [hfilt]
  have hrew : ∀ w ∈ (wordsOfLen k).filter L,
      mVal L w = ((Bset L w).card : ℤ) - (Lset L w).card - (Rset L w).card + 1 := by
    intro w hw
    simp [mVal, (Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB : ∑ w ∈ (wordsOfLen k).filter L, ((Bset L w).card : ℤ) = pCnt L (k + 2) := by
    exact_mod_cast sum_card_Bset hL k
  have hL' : ∑ w ∈ (wordsOfLen k).filter L, ((Lset L w).card : ℤ) = pCnt L (k + 1) := by
    exact_mod_cast sum_card_Lset hL k
  have hR : ∑ w ∈ (wordsOfLen k).filter L, ((Rset L w).card : ℤ) = pCnt L (k + 1) := by
    exact_mod_cast sum_card_Rset hL k
  have hK : (((wordsOfLen k).filter L).card : ℤ) = pCnt L k := rfl
  rw [hB, hL', hR, hK]
  ring

lemma pCnt_diff_eq {L : Word → Prop} (hL : Basic L) (n : ℕ) :
    (pCnt L (n + 1) : ℤ) - pCnt L n =
      ((pCnt L 1 : ℤ) - pCnt L 0) + ∑ k ∈ Finset.range n, ∑ w ∈ wordsOfLen k, mVal L w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 := pCnt_second_diff hL n
    linarith

def boxLT (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)).filter fun p => p.1 + p.2.1 + p.2.2 < n

lemma boxLT_isLower (n : ℕ) : IsLower (boxLT n) := by
  intro p q hpq hq
  simp only [boxLT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
  rcases hpq with ⟨h1, h2, h3⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

lemma wordsIn_boxLT (n : ℕ) : wordsIn (boxLT n) = (Finset.range n).biUnion wordsOfLen := by
  ext w
  simp only [mem_wordsIn, boxLT, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_biUnion, mem_wordsOfLen, parikh]
  have hsum := cnt_sum_eq_length w
  constructor
  · intro h
    exact ⟨w.length, by omega, rfl⟩
  · rintro ⟨k, hk, hlen⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

lemma pCnt_le_three_mul {L : Word → Prop} (hL : Basic L) (hLB : LowerBound L) {n : ℕ} (hn : 1 ≤ n) :
    pCnt L n ≤ 3 * n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [pCnt_one hL]
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hdiff := pCnt_diff_eq hL m
      have h0 := pCnt_zero hL
      have h1 := pCnt_one hL
      have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) wordsOfLen := by
        intro i _ j _ hij
        change Disjoint (wordsOfLen i) (wordsOfLen j)
        rw [Finset.disjoint_left]
        intro w hi hj
        rw [mem_wordsOfLen] at hi hj
        exact hij (hi.symm.trans hj)
      have hsum_eq : ∑ k ∈ Finset.range m, ∑ w ∈ wordsOfLen k, mVal L w =
          ∑ w ∈ wordsIn (boxLT m), mVal L w := by
        rw [wordsIn_boxLT, Finset.sum_biUnion hdisj]
      have hlb : ∑ w ∈ wordsIn (boxLT m), mVal L w ≤ 1 := hLB (boxLT m) (boxLT_isLower m)
      rw [hsum_eq, h0, h1] at hdiff
      omega

/-! ### Reduction from `lang d` to finite `langAt` prefixes -/

lemma prefImage_succ_left (d : ℕ → Bool) (r : ℕ) (w : Word) :
    prefImage d (r + 1) w = subst (d 0) (prefImage (fun k => d (k + 1)) r w) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    change prefImage d (r + 1) (subst (d (r + 1)) w) = _
    rw [ih (subst (d (r + 1)) w)]
    rfl

lemma langAt_of_infix_prefImage (d : ℕ → Bool) (R : ℕ) :
    ∀ r ≤ R, ∀ (c : Letter) (w : Word), w <:+: prefImage d r [c] →
      langAt ((List.range R).map d) w := by
  induction R generalizing d with
  | zero =>
    intro r hr c w hw
    have hr0 : r = 0 := by omega
    subst hr0
    have hc : L_base [c] := by
      rcases fin3_cases c with rfl | rfl | rfl
      · exact L_base_Basic.has0
      · exact L_base_Basic.has1
      · exact L_base_Basic.has2
    exact L_base_Basic.fact hc hw
  | succ R ih =>
    intro r hr c w hw
    have hmap : (List.range (R + 1)).map d = d 0 :: (List.range R).map (fun k => d (k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [hmap]
    cases r with
    | zero =>
      have hB := (langAt_AllInv (d 0 :: (List.range R).map (fun k => d (k + 1)))).basic
      have hc : langAt (d 0 :: (List.range R).map (fun k => d (k + 1))) [c] := by
        rcases fin3_cases c with rfl | rfl | rfl
        · exact hB.has0
        · exact hB.has1
        · exact hB.has2
      exact hB.fact hc hw
    | succ r' =>
      rw [prefImage_succ_left] at hw
      have hih := ih (fun k => d (k + 1)) r' (by omega) c
        (prefImage (fun k => d (k + 1)) r' [c]) List.infix_rfl
      cases h0 : d 0
      · rw [h0] at hw
        exact ⟨prefImage (fun k => d (k + 1)) r' [c], hih, hw⟩
      · rw [h0] at hw
        exact ⟨prefImage (fun k => d (k + 1)) r' [c], hih, hw⟩

lemma main_proof : ∀ (d : ℕ → Bool) (n : ℕ), 1 ≤ n → complexity (lang d) n ≤ 3 * n := by
  classical
  intro d n hn
  set S : Finset Word := (wordsOfLen n).filter (lang d)
  have hcard : complexity (lang d) n = S.card := by
    rw [complexity]
    have heq : {w : Word // w.length = n ∧ lang d w} ≃ {w : Word // w ∈ S} :=
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr x.2.1, x.2.2⟩⟩
        invFun := fun x => ⟨x.1, mem_wordsOfLen.mp (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  set rOf : Word → ℕ := fun w => if h : lang d w then Classical.choose h else 0
  set R : ℕ := S.sup rOf
  have hsub : S ⊆ (wordsOfLen n).filter (langAt ((List.range R).map d)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hlen, hlang⟩
    refine Finset.mem_filter.mpr ⟨hlen, ?_⟩
    have hspec := Classical.choose_spec hlang
    rcases hspec with ⟨c, _, hinf⟩
    have hr_le : Classical.choose hlang ≤ R := by
      have hle : rOf w ≤ R := Finset.le_sup (f := rOf) hw
      simpa [rOf, hlang] using hle
    exact langAt_of_infix_prefImage d R (Classical.choose hlang) hr_le c w hinf
  have hle1 : S.card ≤ pCnt (langAt ((List.range R).map d)) n := by
    simpa [pCnt] using Finset.card_le_card hsub
  have hinv := langAt_AllInv ((List.range R).map d)
  have hle2 : pCnt (langAt ((List.range R).map d)) n ≤ 3 * n :=
    pCnt_le_three_mul hinv.basic hinv.lb hn
  omega

end Arxiv241002032Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_02032.main :=
  Arxiv241002032Proof.main_proof
