import OMAReductions.R_Erdos128_erdos_128_R3

/-!
Reduction Erdos128.erdos_128.R3.H1.R1 of step Erdos128.erdos_128.R3.H1
Credit: @Need17Bread

Unconditionally proves Erdős Problem 128 for all C5-homomorphic graphs (the extremal
family of the conjecture) via Cauchy-Schwarz on the 10 cyclic halves, eliminating them
from R3.H1. Splits the remaining non-C5-homomorphic 3-colorable core at minimum degree n/3:
  H1: minimum degree > n/3 (homomorphic to higher Andrásfai graphs),
  H2: minimum degree ≤ n/3 (the tightened non-C5-homomorphic 3-colorable core).
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1

open Finset

private lemma induce_edge_card_le_prod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A B : Finset V)
    (hcover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ A.card * B.card := by
  classical
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hinj : Function.Injective (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have hsub : Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
      (G.induce (S : Set V)).edgeSet ⊆ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      rcases hcover u.1 u.2 v.1 v.2 hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(u.1, v.1), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(v.1, u.1), Finset.mem_product.mpr ⟨hv, hu⟩, by simp [g, Sym2.eq_swap]⟩)
  calc
    (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
        (G.induce (S : Set V)).edgeSet).ncard
      ≤ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((A ×ˢ B).image g).card := Set.ncard_coe_finset _
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B

private lemma fin5_not_adj_step2 :
    ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) →
      (a + 1 = b ∨ b + 1 = a) → False := by
  decide

private lemma fin5_adj_triple_right :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 2 ∨ b = i + 3) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i + 2 ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i + 2) := by
  decide

private lemma fin5_adj_triple_left :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 4) →
      (b = i ∨ b = i + 2 ∨ b = i + 4) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i ∧ b = i + 4) ∨ (a = i + 4 ∧ b = i) := by
  decide

private lemma cauchy_schwarz_five (m s0 s1 s2 s3 s4 : ℕ)
    (hsum : s0 + s1 + s2 + s3 + s4 = 4 * m)
    (h0 : s0 ≤ m) (h1 : s1 ≤ m) (h2 : s2 ≤ m) (h3 : s3 ≤ m) (h4 : s4 ≤ m) :
    25 * s0 * (m - s0) ≤ 4 * m ^ 2 ∨
    25 * s1 * (m - s1) ≤ 4 * m ^ 2 ∨
    25 * s2 * (m - s2) ≤ 4 * m ^ 2 ∨
    25 * s3 * (m - s3) ≤ 4 * m ^ 2 ∨
    25 * s4 * (m - s4) ≤ 4 * m ^ 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨g0, g1, g2, g3, g4⟩
  zify [h0, h1, h2, h3, h4] at hsum g0 g1 g2 g3 g4
  have hident :
      25 * (s0 : ℤ) * (m - s0) + 25 * (s1 : ℤ) * (m - s1) +
      25 * (s2 : ℤ) * (m - s2) + 25 * (s3 : ℤ) * (m - s3) +
      25 * (s4 : ℤ) * (m - s4) +
      (5 * (s0 : ℤ) - 4 * m) ^ 2 + (5 * (s1 : ℤ) - 4 * m) ^ 2 +
      (5 * (s2 : ℤ) - 4 * m) ^ 2 + (5 * (s3 : ℤ) - 4 * m) ^ 2 +
      (5 * (s4 : ℤ) - 4 * m) ^ 2 = 20 * (m : ℤ) ^ 2 := by
    linear_combination -15 * (m : ℤ) * hsum
  linarith [sq_nonneg (5 * (s0 : ℤ) - 4 * m),
            sq_nonneg (5 * (s1 : ℤ) - 4 * m),
            sq_nonneg (5 * (s2 : ℤ) - 4 * m),
            sq_nonneg (5 * (s3 : ℤ) - 4 * m),
            sq_nonneg (5 * (s4 : ℤ) - 4 * m)]

private lemma c5_hom_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (heven : 2 ∣ Fintype.card V)
    (hC5 : ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨φ, hφ⟩ := hC5
  obtain ⟨m, hm⟩ := heven
  let P : Fin 5 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let x : Fin 5 → ℕ := fun i => (P i).card
  let s : Fin 5 → ℕ := fun i => x i + x (i + 2)
  have hmemP : ∀ (i : Fin 5) (v : V), v ∈ P i ↔ φ v = i := by
    intro i v
    simp [P]
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hmemP] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have hsum_x : x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m := by
    have hpart : (Finset.univ : Finset (Fin 5)).biUnion P = Finset.univ := by
      ext v; simp [P]
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij), Finset.card_univ, hm] at hcard
    rw [Fin.sum_univ_five] at hcard
    exact hcard
  by_cases hbig : ∃ i : Fin 5, m ≤ s i
  · obtain ⟨i, hi⟩ := hbig
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    let S : Finset V := P i ∪ P (i + 2)
    have hScard : S.card = s i := by
      simp only [S, s, x, Finset.card_union_of_disjoint (hdisj i (i + 2) hne02)]
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have h0 := induce_edge_card_le_prod G S ∅ ∅ (by
        intro u hu v hv hadj
        have hφu : φ u = i ∨ φ u = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hu
        have hφv : φ v = i ∨ φ v = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hv
        exact False.elim (fin5_not_adj_step2 i (φ u) (φ v) hφu hφv (hφ u v hadj)))
      simpa using h0
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]
      omega
    · omega
  · push Not at hbig
    have hs0 : s 0 = x 0 + x 2 := rfl
    have hs1 : s 1 = x 1 + x 3 := rfl
    have hs2 : s 2 = x 2 + x 4 := rfl
    have hs3 : s 3 = x 3 + x 0 := rfl
    have hs4 : s 4 = x 4 + x 1 := rfl
    have hsum_s : s 0 + s 1 + s 2 + s 3 + s 4 = 4 * m := by omega
    have hsum_rot : ∀ j : Fin 5,
        x j + x (j + 1) + x (j + 2) + x (j + 3) + x (j + 4) = 2 * m := by
      intro j
      fin_cases j
      · change x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m; omega
      · change x 1 + x 2 + x 3 + x 4 + x 0 = 2 * m; omega
      · change x 2 + x 3 + x 4 + x 0 + x 1 = 2 * m; omega
      · change x 3 + x 4 + x 0 + x 1 + x 2 = 2 * m; omega
      · change x 4 + x 0 + x 1 + x 2 + x 3 = 2 * m; omega
    have hex : ∃ i : Fin 5, 25 * s i * (m - s i) ≤ 4 * m ^ 2 := by
      rcases cauchy_schwarz_five m (s 0) (s 1) (s 2) (s 3) (s 4) hsum_s
          (le_of_lt (hbig 0)) (le_of_lt (hbig 1)) (le_of_lt (hbig 2))
          (le_of_lt (hbig 3)) (le_of_lt (hbig 4)) with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨i, hi_cs⟩ := hex
    have hsi_lt : s i < m := hbig i
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    by_cases hcmp : x (i + 2) ≤ x i
    · have h42 : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
      have hne03 : i ≠ i + 3 := by fin_cases i <;> decide
      have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
      have hle3 : m - s i ≤ (P (i + 3)).card := by
        have hrot := hsum_rot i
        have hlt4 : x (i + 4) + x (i + 1) < m := by
          have := hbig (i + 4)
          simpa only [s, h42] using this
        change m - (x i + x (i + 2)) ≤ x (i + 3)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle3
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 3) hne03).mono_right hTsub,
           (hdisj (i + 2) (i + 3) hne23).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne03 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne23 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x (i + 2) * (m - s i) := by
        have hle := induce_edge_card_le_prod G S (P (i + 2)) T (by
          intro u hu v hv hadj
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 3 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 3 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_right i (φ u) (φ v) hφu hφv (hφ u v hadj) with
              ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · exact Or.inl ⟨(hmemP (i + 2) u).mpr hu2, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP (i + 2) v).mpr hv2⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x (i + 2) ≤ 25 * s i := by
          change 50 * x (i + 2) ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x (i + 2) * (m - s i)) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x (i + 2)) * (m - s i) := by ring
          _ ≤ (25 * s i) * (m - s i) := Nat.mul_le_mul_right (m - s i) h2
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring
    · have h12 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      have hne04 : i ≠ i + 4 := by fin_cases i <;> decide
      have hne24 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
      have hle4 : m - s i ≤ (P (i + 4)).card := by
        have hrot := hsum_rot i
        have hlt1 : x (i + 1) + x (i + 3) < m := by
          have := hbig (i + 1)
          simpa only [s, h12] using this
        change m - (x i + x (i + 2)) ≤ x (i + 4)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle4
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 4) hne04).mono_right hTsub,
           (hdisj (i + 2) (i + 4) hne24).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 4 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne04 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne24 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x i * (m - s i) := by
        have hle := induce_edge_card_le_prod G S (P i) T (by
          intro u hu v hv hadj
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 4 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 4 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_left i (φ u) (φ v) hφu hφv (hφ u v hadj) with
              ⟨hu0, hv4⟩ | ⟨hu4, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv4⟩
          · exact Or.inr ⟨hmemT u hu hu4, (hmemP i v).mpr hv0⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x i ≤ 25 * s i := by
          change 50 * x i ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x i * (m - s i)) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x i) * (m - s i) := by ring
          _ ≤ (25 * s i) * (m - s i) := Nat.mul_le_mul_right (m - s i) h2
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H1 := by
  intro h1 h2 V _ G hcf h4 hcol hexp hmatch hdel
  by_cases hC5 : ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u
  · have h2div : 2 ∣ Fintype.card V := dvd_trans (by norm_num) h4
    exact c5_hom_sparse_half G h2div hC5
  · by_cases hdeg : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard
    · exact h1 V G hcf h4 hcol hC5 hdeg hexp hmatch hdel
    · push Not at hdeg
      exact h2 V G hcf h4 hcol hC5 hdeg hexp hmatch hdel

end OMA.R_Erdos128_erdos_128_R3_H1_R1
