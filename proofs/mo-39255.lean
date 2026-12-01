import OMAStatements.S_mo_39255

theorem OMA.solution : type_of% @OMA.S_mo_39255.main := by
  intro n B v hB
  let u : Matrix (Fin n) Unit ℂ := Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ))
  let w : Matrix Unit (Fin n) ℂ := Matrix.replicateRow Unit v
  have hfac : B + u * w = B * (1 + (B⁻¹ * u) * w) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB,
      Matrix.one_mul]
  rw [hfac, Matrix.det_mul]
  congr 1
  let A : Matrix (Fin n) Unit ℂ := B⁻¹ * u
  have hblock :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) A 0 1 *
        Matrix.fromBlocks (1 + A * w) 0 (-w) 1 =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 (-w) 1 *
        Matrix.fromBlocks 1 A 0 (1 + w * A) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    congr 1 <;> abel
  have hdet := congrArg Matrix.det hblock
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one] at hdet
  simpa only [A, Matrix.mul_assoc] using hdet
