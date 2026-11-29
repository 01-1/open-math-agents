import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3
import Mathlib

namespace OMA.APMono

theorem free_mono {S : Set ℕ} {k k' : ℕ} (hk : 2 ≤ k) (hkk : k ≤ k')
    (h : S.IsAPOfLengthFree k) : S.IsAPOfLengthFree k' := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hT'⟩ := hAP
  exfalso
  have hmem : ∀ i : ℕ, i < k' → a + i * d ∈ T := by
    intro i hi
    rw [hT']
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra hd0
    have hd' : d = 0 := by omega
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hT', hd']
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    have h1 : (1 : ℕ∞) = (k' : ℕ∞) := by simpa using hcard
    have h2 : (1 : ℕ) = k' := by exact_mod_cast h1
    omega
  let f : ℕ → ℕ := fun i => a + i * d
  let U : Finset ℕ := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hU : ((U : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
    ext x
    simp [U, f]
  have hcardU : U.card = k := by simp [U, Finset.card_image_of_injective _ hf]
  have hsub : (U : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hT (hmem i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkk))
  have h3 := h _ hsub ⟨a, d, by simp [hcardU], hU⟩
  have h4 : k ≤ 1 := by exact_mod_cast h3
  omega

theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hAP
  obtain ⟨a, d, hcard, -⟩ := hAP
  have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
  rw [he] at hcard
  have h0 : (0 : ℕ∞) = (k : ℕ∞) := by simpa using hcard
  rw [← h0]
  exact zero_le_one

theorem r_mono (k k' N : ℕ) (hk : 2 ≤ k) (hkk : k ≤ k') :
    Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k' N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  · exact ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩
  · rintro _ ⟨U, hU, hfree, rfl⟩
    exact ⟨U, hU, free_mono hk hkk hfree, rfl⟩

end OMA.APMono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3.H1 := by
  intro k k1 N hk hkk
  exact OMA.APMono.r_mono k k1 N hk hkk
