import OMAStatements.S_mo_384700
import Mathlib

open OMA.S_mo_384700

namespace OMA_mo_384700_Proof

private lemma sum_eq_of_mem_words : ∀ (n : ℕ) (w : List ℕ), w ∈ words n → w.sum = n
  | 0, w, hw => by
    simp only [words, List.mem_singleton] at hw
    subst hw; rfl
  | 1, w, hw => by
    simp only [words, List.mem_singleton] at hw
    subst hw; rfl
  | n + 2, w, hw => by
    simp only [words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [sum_eq_of_mem_words (n + 1) u hu]; omega
    · simp [sum_eq_of_mem_words n u hu]; omega

private lemma partitionCoeff_zero (t : ℂ) : partitionCoeff t 0 = 1 := by
  simp [partitionCoeff, words, wordWeight]

private lemma partitionCoeff_one (t : ℂ) : partitionCoeff t 1 = 1 - t := by
  simp [partitionCoeff, words, wordWeight]

private lemma partitionCoeff_succ_succ (t : ℂ) (n : ℕ) :
    partitionCoeff t (n + 2) =
      (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) *
        (partitionCoeff t (n + 1) + (1 - t) * partitionCoeff t n) := by
  unfold partitionCoeff
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((words (n + 1)).map (wordWeight t ∘ (1 :: ·))).sum =
      (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) * ((words (n + 1)).map (wordWeight t)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left (fun w hw => ?_)
    have hsum : w.sum = n + 1 := sum_eq_of_mem_words (n + 1) w hw
    simp only [Function.comp_apply, wordWeight, hsum]
    have heq : 1 + (n + 1) = n + 2 := by omega
    rw [heq]
    ring
  have h2 : ((words n).map (wordWeight t ∘ (2 :: ·))).sum =
      (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) * (1 - t) * ((words n).map (wordWeight t)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left (fun w hw => ?_)
    have hsum : w.sum = n := sum_eq_of_mem_words n w hw
    simp only [Function.comp_apply, wordWeight, hsum]
    have heq : 2 + n = n + 2 := by omega
    rw [heq]
    ring
  rw [h1, h2]
  ring

private lemma partitionCoeff_at_one : ∀ n : ℕ, partitionCoeff 1 n = if n = 0 then 1 else 0
  | 0 => by simp [partitionCoeff_zero]
  | 1 => by simp [partitionCoeff_one]
  | n + 2 => by
    rw [partitionCoeff_succ_succ 1 n, partitionCoeff_at_one (n + 1)]
    simp

private lemma partitionCoeff_eq_heun (t ρ μ s : ℂ) (ht : t ≠ 1)
    (hsum : ρ + μ = 1) (hprod : ρ * μ = t - 1) (hs : s ^ 2 = t) :
    ∀ n : ℕ, partitionCoeff t n =
      ρ ^ n * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n
  | 0 => by simp [partitionCoeff_zero, heunCoeff]
  | 1 => by
    have hρμ : ρ * μ ≠ 0 := by rw [hprod]; exact sub_ne_zero.mpr ht
    have hρ : ρ ≠ 0 := left_ne_zero_of_mul hρμ
    have hμ : μ ≠ 0 := right_ne_zero_of_mul hρμ
    rw [partitionCoeff_one, heunCoeff, pow_one]
    field_simp [hρ, hμ]
    linear_combination hprod
  | n + 2 => by
    have hρμ : ρ * μ ≠ 0 := by rw [hprod]; exact sub_ne_zero.mpr ht
    have hρ : ρ ≠ 0 := left_ne_zero_of_mul hρμ
    have hμ : μ ≠ 0 := right_ne_zero_of_mul hρμ
    have ih1 := partitionCoeff_eq_heun t ρ μ s ht hsum hprod hs (n + 1)
    have ih0 := partitionCoeff_eq_heun t ρ μ s ht hsum hprod hs n
    rw [partitionCoeff_succ_succ, ih1, ih0]
    conv_rhs => rw [heunCoeff]
    generalize heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) = h1
    generalize heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n = h0
    have hcast : ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 1 + 1 := by push_cast; ring
    have hj : ((n : ℂ) + 1 + 1) ≠ 0 := by
      rw [← hcast]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hcast]
    have ht_eq : t = ρ * μ + 1 := by linear_combination -hprod
    have h1_eq : (1 + ρ / μ) = 1 / μ := by field_simp [hμ]; linear_combination hsum
    have hP : ((n : ℂ) + 1 - 1 + (2 + s)) * ((n : ℂ) + 1 - 1 + (2 - s)) =
        ((n : ℂ) + 1 + 1) ^ 2 - t := by
      linear_combination -hs
    rw [h1_eq, hP, ht_eq]
    field_simp [hρ, hμ, hj]
    have hμ_eq : μ = 1 - ρ := by linear_combination hsum
    rw [hμ_eq]
    ring

end OMA_mo_384700_Proof

open OMA_mo_384700_Proof

theorem OMA.solution : type_of% @OMA.S_mo_384700.main := by
  refine ⟨partitionCoeff_at_one, ?_⟩
  intro t ρ μ s ht hsum hprod hs n
  exact partitionCoeff_eq_heun t ρ μ s ht hsum hprod hs n
