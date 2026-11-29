import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1
-- Credit: @futurum-dev
-- The helper lemma apFree_iff is copied from the merged reduction Erdos142.erdos_142.variants.lower.R3 (credit @mucoucah).

/-! Hall's marriage theorem. Join i to j when A i ∪ B j has no crossing progression. For a set I of left indices
with neighbourhood N, the hypothesis applied to I and the complement of N gives |I| + (q - |N|) <= q, which is
Hall's condition. An injection f with i joined to f i is a bijection of Fin q, and C i = A i ∪ B (f i) is free of
three-term progressions: a progression in it lies in A i, or in B (f i), or crosses D. -/

namespace OMA142Hall

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end OMA142Hall

open Finset OMA142Hall in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro q D A B hA hB hH0
  let crosses : ℕ → Finset ℕ → Prop := fun D S =>
    ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2 * d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S
  have hH : ∀ I J : Finset (Fin q), q < I.card + J.card →
      ∃ i ∈ I, ∃ j ∈ J, ¬ crosses D (A i ∪ B j) := hH0
  have hall : ∀ I : Finset (Fin q), I.card ≤
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j)))).card := by
    intro I
    by_contra hlt
    rw [not_le] at hlt
    have hc := Finset.card_compl (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hc
    have hle := Finset.card_le_univ (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hle
    obtain ⟨i, hi, j, hj, hij⟩ := hH I
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))ᶜ (by omega)
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  refine ⟨fun i => A i ∪ B (f i), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hxi⟩
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, rfl⟩ := hsurj j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hxj⟩
  · intro i
    have hcr : ¬ crosses D (A i ∪ B (f i)) := (Finset.mem_filter.mp (hft i)).2
    have hAi := (apFree_iff (by norm_num : 1 < 3)).mp (hA i).2
    have hBi := (apFree_iff (by norm_num : 1 < 3)).mp (hB (f i)).2
    refine (apFree_iff (by norm_num : 1 < 3)).mpr ?_
    rintro ⟨a, d, hd, h⟩
    have h0 : a ∈ A i ∪ B (f i) := by simpa using h 0 (by norm_num)
    have h1 : a + d ∈ A i ∪ B (f i) := by simpa using h 1 (by norm_num)
    have h2 : a + 2 * d ∈ A i ∪ B (f i) := by simpa using h 2 (by norm_num)
    have hAr : ∀ x ∈ A i, 1 ≤ x ∧ x ≤ D := fun x hx => Finset.mem_Icc.mp ((hA i).1 hx)
    have hBr : ∀ x ∈ B (f i), D + 1 ≤ x ∧ x ≤ 2 * D := fun x hx => Finset.mem_Icc.mp ((hB (f i)).1 hx)
    by_cases hlow : a + 2 * d ≤ D
    · refine hAi ⟨a, d, hd, fun k hk => ?_⟩
      have hk' := h k hk
      rw [Finset.mem_coe] at hk' ⊢
      rcases Finset.mem_union.mp hk' with hx | hx
      · exact hx
      · have := (hBr _ hx).1
        have : k * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
        omega
    · by_cases hhigh : D < a
      · refine hBi ⟨a, d, hd, fun k hk => ?_⟩
        have hk' := h k hk
        rw [Finset.mem_coe] at hk' ⊢
        rcases Finset.mem_union.mp hk' with hx | hx
        · have := (hAr _ hx).2
          omega
        · exact hx
      · exact hcr ⟨a, d, hd, by omega, by omega, h0, h1, h2⟩
