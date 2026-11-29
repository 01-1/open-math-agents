import OMAStatements.S_mo_57253
import Mathlib

/-!
MathOverflow 57253. Given `t` and `d`, put `r = -t - 1 - d` and take the symmetric matrix
`M = [[2 + d ^ 2, -t - 1, 1], [-t - 1, r ^ 2 + 2, r], [1, r, 1]]`. Its quadratic form is
`(x₂ + x₀ + r x₁) ^ 2 + x₀ ^ 2 + (d x₀ + x₁) ^ 2 + x₁ ^ 2`, so `M` is positive definite. Deleting
the second row and the first column leaves `[[-t - 1, 1], [r, 1]]`, of trace `-t` and
determinant `d`.
-/

open Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_57253.main := by
  intro t d
  refine ⟨!![2 + d ^ 2, -t - 1, 1; -t - 1, (-t - 1 - d) ^ 2 + 2, -t - 1 - d; 1, -t - 1 - d, 1],
    ?_, ?_⟩
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have hform : star x ⬝ᵥ ((!![2 + d ^ 2, -t - 1, 1; -t - 1, (-t - 1 - d) ^ 2 + 2, -t - 1 - d;
          1, -t - 1 - d, 1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) =
          (x 2 + x 0 + (-t - 1 - d) * x 1) ^ 2 + x 0 ^ 2 + (d * x 0 + x 1) ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        ring
      rw [hform]
      by_cases h0 : x 0 = 0
      · by_cases h1 : x 1 = 0
        · have h2 : x 2 ≠ 0 := by
            intro h2
            apply hx
            ext i
            fin_cases i
            · simpa using h0
            · simpa using h1
            · simpa using h2
          have h2' : 0 < x 2 ^ 2 := by positivity
          have e : (x 2 + x 0 + (-t - 1 - d) * x 1) ^ 2 + x 0 ^ 2 + (d * x 0 + x 1) ^ 2 + x 1 ^ 2 =
              x 2 ^ 2 := by
            rw [h0, h1]; ring
          rw [e]
          exact h2'
        · have h1' : 0 < x 1 ^ 2 := by positivity
          nlinarith [sq_nonneg (x 2 + x 0 + (-t - 1 - d) * x 1), sq_nonneg (d * x 0 + x 1),
            sq_nonneg (x 0)]
      · have h0' : 0 < x 0 ^ 2 := by positivity
        nlinarith [sq_nonneg (x 2 + x 0 + (-t - 1 - d) * x 1), sq_nonneg (d * x 0 + x 1),
          sq_nonneg (x 1)]
  · have e10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
    have e11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    have e00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    have e01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [Matrix.charpoly_fin_two]
    have htr : (Matrix.submatrix
        (!![2 + d ^ 2, -t - 1, 1; -t - 1, (-t - 1 - d) ^ 2 + 2, -t - 1 - d; 1, -t - 1 - d, 1] :
          Matrix (Fin 3) (Fin 3) ℝ) (1 : Fin 3).succAbove (0 : Fin 3).succAbove).trace = -t := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.submatrix_apply, e10, e11, e00, e01]
      simp
    have hdet : (Matrix.submatrix
        (!![2 + d ^ 2, -t - 1, 1; -t - 1, (-t - 1 - d) ^ 2 + 2, -t - 1 - d; 1, -t - 1 - d, 1] :
          Matrix (Fin 3) (Fin 3) ℝ) (1 : Fin 3).succAbove (0 : Fin 3).succAbove).det = d := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, e10, e11, e00, e01]
      simp
    rw [htr, hdet, map_neg]
    ring
