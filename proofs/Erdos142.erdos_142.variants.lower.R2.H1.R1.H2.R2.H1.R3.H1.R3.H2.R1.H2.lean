import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1
-- Credit: @futurum-dev
-- The helper lemmas apFree_iff and card_le_r are copied from the merged reduction
-- Erdos142.erdos_142.variants.lower.R3 (credit @mucoucah).

/-! The cube of the threshold is (K+1)^3 N r_3(N)^2, and r_3(N) >= 1 for N >= 1 (a singleton has no 3-term
progression), so the threshold is strictly above the cubic bound K N r_3(N)^2. -/

namespace OMA142Thr

open Erdos142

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma one_le_r {N : ℕ} (hN : 0 < N) : 1 ≤ r 3 N := by
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    refine (apFree_iff (k := 3) (by norm_num)).mpr ?_
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp at h0 h1
    omega
  have h := card_le_r (k := 3) (N := N) (S := {1}) (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega) hfree
  simpa using h

end OMA142Thr

open Erdos142 OMA142Thr in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H2 := by
  intro K N A hN _ _ hle hge
  have hr : (1 : ℝ) ≤ (r 3 N : ℝ) := by exact_mod_cast one_le_r hN
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hpow : ((((r 3 N : ℝ)) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = ((r 3 N : ℝ) / (N : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hle' : (A.card : ℝ) ^ 3 ≤ (K : ℝ) * (N : ℝ) * (r 3 N : ℝ) ^ 2 := by exact_mod_cast hle
  rw [mul_pow, hpow] at hge
  have e : (((K : ℝ) + 1) * (N : ℝ)) ^ 3 * ((r 3 N : ℝ) / (N : ℝ)) ^ 2
      = ((K : ℝ) + 1) ^ 3 * ((N : ℝ) * (r 3 N : ℝ) ^ 2) := by
    field_simp
  rw [e] at hge
  have hpos : (0 : ℝ) < (N : ℝ) * (r 3 N : ℝ) ^ 2 := by positivity
  have hK3 : (K : ℝ) < ((K : ℝ) + 1) ^ 3 := by nlinarith [pow_nonneg hK 3, pow_nonneg hK 2]
  have := mul_lt_mul_of_pos_right hK3 hpos
  nlinarith
