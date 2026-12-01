import OMAStatements.S_mo_74976
import Mathlib
open OMA.S_mo_74976

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hz := hp.ne'
  constructor
  · have hh : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i+1 : ℕ) : ℝ)⁻¹ := by simp [harmonic]
    have ht (i : ℕ) : ((n : ℝ) - (i+1 : ℕ)) / (i+1 : ℕ) = n * ((i+1 : ℕ) : ℝ)⁻¹ - 1 := by
      have hi : ((i+1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [sub_div, div_self hi, div_eq_mul_inv]
    simp only [F, f, ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hh]
    simp
    field_simp
    <;> ring
  · have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simp [Real.eulerMascheroniSeq', hn.ne'] at hu
    unfold Real.eulerMascheroniSeq at hl
    unfold f
    constructor
    · linarith
    · have h := Real.log_le_sub_one_of_pos (x := ((n:ℝ)+1)/n) (by positivity)
      rw [Real.log_div (by positivity) hz] at h
      have he : ((n:ℝ)+1)/n - 1 = 1/n := by field_simp; ring
      rw [he] at h
      linarith
