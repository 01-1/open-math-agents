import OMAStatements.S_mse_1414857
import Mathlib

namespace OMA.Mse1414857

open OMA.S_mse_1414857

/-- If the fractional part of `x` is `1/3` or `2/3`, then `3 * x` is an integer. -/
lemma fract_three_mul (x : ℝ) (h : Int.fract x = 1 / 3 ∨ Int.fract x = 2 / 3) :
    Int.fract (3 * x) = 0 := by
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  rcases h with h | h
  · have e : 3 * x = ((3 * ⌊x⌋ + 1 : ℤ) : ℝ) := by
      push_cast; rw [h] at hx; linarith
    rw [e]; exact Int.fract_intCast _
  · have e : 3 * x = ((3 * ⌊x⌋ + 2 : ℤ) : ℝ) := by
      push_cast; rw [h] at hx; linarith
    rw [e]; exact Int.fract_intCast _

end OMA.Mse1414857

theorem OMA.solution : type_of% @OMA.S_mse_1414857.main := by
  rintro ⟨t, h12, -, h14⟩
  unfold OMA.S_mse_1414857.circDist at h12 h14
  have e1 : (1 * t - 2 * t : ℝ) = -t := by ring
  have e2 : (1 * t - 4 * t : ℝ) = 3 * (-t) := by ring
  rw [e1] at h12
  rw [e2] at h14
  have hf : Int.fract (-t) = 1 / 3 ∨ Int.fract (-t) = 2 / 3 := by
    rcases min_choice (Int.fract (-t)) (1 - Int.fract (-t)) with h | h
    · left; rw [h] at h12; exact h12
    · right; rw [h] at h12; linarith
  rw [OMA.Mse1414857.fract_three_mul (-t) hf] at h14
  norm_num at h14
