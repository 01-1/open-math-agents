import OMAStatements.S_mo_231973

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hO hQ
  have hdet : Qᵀ.det = 1 := by rw [det_transpose]; exact hQ
  have hC : ∀ i j, (Qᵀ * Q.submatrix id Sum.inr) i j = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ) i (Sum.inr j) := by
    intro i j
    rw [← hO]
    simp [Matrix.mul_apply]
  have key : Qᵀ * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks (Qᵀ.submatrix Sum.inl id * B) 0 (Qᵀ.submatrix Sum.inr id * B) 1 := by
    rw [Matrix.mul_fromCols]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [fromCols, fromBlocks, Matrix.mul_apply]
    · rw [fromCols_apply_inr, hC]; simp [fromBlocks]
    · simp [fromCols, fromBlocks, Matrix.mul_apply]
    · rw [fromCols_apply_inr, hC]; simp [fromBlocks, Matrix.one_apply]
  calc ((Qᵀ.submatrix Sum.inl id) * B).det
      = (fromBlocks (Qᵀ.submatrix Sum.inl id * B) 0 (Qᵀ.submatrix Sum.inr id * B) 1).det := by
        rw [det_fromBlocks_zero₁₂, det_one, mul_one]
    _ = (Qᵀ * fromCols B (Q.submatrix id Sum.inr)).det := by rw [key]
    _ = (fromCols B (Q.submatrix id Sum.inr)).det := by rw [det_mul, hdet, one_mul]
