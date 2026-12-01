import OMAStatements.S_mo_149604
import Mathlib
open OMA.S_mo_149604
private theorem pp (k : ℕ) : 0 < P k 1 := by
  cases k with
  | zero => norm_num [P]
  | succ k =>
    apply div_pos _ (by positivity : 0 < (k.factorial : ℝ))
    apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    · intro x hx
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _)
    · exact ⟨1, by simp, by simp [Real.exp_pos]⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149604.main) := by
  intro h
  let l := max 1 (10 / P 3 1)
  have hl : 1 ≤ l := le_max_left ..
  have h0 : 0 < l := by linarith
  have hh : 10 ≤ l * P 3 1 := (div_le_iff₀ (pp 3)).mp (le_max_right ..)
  have h1 := (h 3 l 1 1 h0 (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [S, cut, Finset.sum_range_succ, Nat.choose] at h1
  have a := pp 0
  have b := pp 1
  have d := pp 2
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg l)
  have hl' := mul_le_mul_of_nonneg_left hl h0.le
  nlinarith [mul_pos b h0, mul_pos d (sq_pos_of_pos h0)]
