import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R2
-- Credit: @weed1231
-- Monotonicity in the progression length: the first k terms of a (k+1)-term progression
-- form a k-term progression, so k-AP-free sets are (k+1)-AP-free; iterate by induction.

namespace OMA.W142Mono

open Erdos142

theorem setMono (k : ℕ) (S : Set ℕ) (hk : 2 ≤ k) (hS : S.IsAPOfLengthFree k) :
    S.IsAPOfLengthFree (k + 1 : ℕ) := by
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hAP
  have hd : d ≠ 0 := by
    rintro rfl
    have h1 : t = {a} := by
      rw [heq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by simp, rfl⟩
    rw [← Set.encard, h1, Set.encard_singleton] at hcard
    have h2 : (k + 1 : ℕ) = 1 := by exact_mod_cast hcard.symm
    omega
  set t' : Set ℕ := {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), a + n • d = x} with ht'
  have hsub : t' ⊆ S := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := hx
    apply ht
    rw [heq]
    refine ⟨n, ?_, rfl⟩
    have : n < k := by exact_mod_cast hn
    exact_mod_cast (show n < k + 1 by omega)
  have hfin : t' = ((Finset.range k).image (fun n => a + n * d) : Set ℕ) := by
    ext x
    simp only [ht', Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n h
    simp only [add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) h
  have hc : ENat.card t' = (k : ℕ∞) := by
    rw [← Set.encard, hfin, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  have := hS t' hsub ⟨a, d, hc, ht'⟩
  have : k ≤ 1 := by exact_mod_cast this
  omega

theorem emptyFree (k : ℕ) (hk : 2 ≤ k) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  rw [Finset.coe_empty, Set.subset_empty_iff] at ht
  subst ht
  exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)))

theorem rMono (k N : ℕ) (hk : 2 ≤ k) : r k N ≤ r (k + 1) N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  · exact ⟨0, ∅, Finset.empty_subset _, emptyFree k hk, rfl⟩
  · rintro m ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS, setMono k S hk hfree, rfl⟩

end OMA.W142Mono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2.H1 := by
  intro k k' N hk hkk'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (OMA.W142Mono.rMono (k + j) N (by omega))
