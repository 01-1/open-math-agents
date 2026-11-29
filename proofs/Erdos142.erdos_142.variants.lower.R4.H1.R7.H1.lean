import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7
import Mathlib
/-!
Erdős 142, step lower.R4.H1.R7.H1: r_k(N) ≤ r_(k+1)(N) for k ≥ 2.
Proof: for k ≥ 2 a finite set is free of k-term progressions exactly when it contains no
a, a + d, …, a + (k - 1) d with d > 0. The first k terms of a (k + 1)-term progression form a
k-term progression, so a k-free set is (k + 1)-free, and the supremum defining r_(k+1)(N) runs
over a larger family of subsets of [1, N].
-/

namespace E142Mono

/-- A progression-free finite set contains no explicit progression of positive step. -/
lemma noAP_of_apFree {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hfree : (V : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V := by
  rintro ⟨a, d, hd, hmem⟩
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (Finset.range k).image (fun i : ℕ => a + i * d) :=
    ⟨_, rfl⟩
  have hcard : P.card = k := by
    rw [hP, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : (P : Set ℕ) ⊆ (V : Set ℕ) := by
    intro x hx
    rw [hP] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard
    · ext x
      simp [hP]
  exact hk'.not_ge (hfree _ hsub hap)

/-- A finite set with no explicit progression of positive step is progression free. -/
lemma apFree_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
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

end E142Mono

/-- A k-free set is (k + 1)-free, so the family defining r_(k+1)(N) contains the one for r_k(N). -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H1 := by
  intro k N hk
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup'
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · rintro _ ⟨S, hS, hfree, rfl⟩
    refine ⟨S, hS, ?_, rfl⟩
    have hno := E142Mono.noAP_of_apFree (by omega : 1 < k) hfree
    exact E142Mono.apFree_of_noAP (by omega : 1 < k + 1)
      (fun ⟨a, d, hd, hmem⟩ => hno ⟨a, d, hd, fun i hi => hmem i (by omega)⟩)
