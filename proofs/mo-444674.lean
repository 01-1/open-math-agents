import OMAStatements.S_mo_444674

open scoped Matrix

namespace OMA.X_mo_444674

open OMA.S_mo_444674

def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
noncomputable def Q : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 3, 1 / 3; 2 / 3, -1 / 3]

theorem PQ : P * Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem Pinv : P⁻¹ = Q := Matrix.inv_eq_right_inv PQ

theorem Punit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (Matrix.isUnit_det_of_right_inverse PQ)

theorem decomp (t : ℂ) :
    t • systemMatrix = P * Matrix.diagonal ![2 * t, -t] * P⁻¹ := by
  rw [Pinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P, Q, systemMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.vecMul_diagonal] <;> ring

theorem expformula (t : ℂ) (z : Fin 2 → ℂ) :
    NormedSpace.exp (t • systemMatrix) *ᵥ z =
      ![Complex.exp (2 * t) * ((z 0 + z 1) / 3) + Complex.exp (-t) * ((2 * z 0 - z 1) / 3),
        2 * Complex.exp (2 * t) * ((z 0 + z 1) / 3) - Complex.exp (-t) * ((2 * z 0 - z 1) / 3)] := by
  rw [decomp, Matrix.exp_conj _ _ Punit, Matrix.exp_diagonal, Pinv]
  ext i
  fin_cases i <;>
    simp [P, Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.vecMul_diagonal, Matrix.diagonal_apply, Pi.exp_def,
      Complex.exp_eq_exp_ℂ] <;> ring

end OMA.X_mo_444674

open OMA.S_mo_444674 OMA.X_mo_444674 in
theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, expformula]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [cubic, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : Complex.exp (2 * t) * Complex.exp (-t) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
    linear_combination (z₀ 0 + z₀ 1) * (2 * z₀ 0 - z₀ 1) ^ 2 * h
  · intro hc
    set a := (z₀ 0 + z₀ 1) / 3
    set b := (2 * z₀ 0 - z₀ 1) / 3
    set a' := (z 0 + z 1) / 3
    set b' := (2 * z 0 - z 1) / 3
    have hc0 : cubic z₀ = 27 * a * b ^ 2 := by simp only [cubic, a, b]; ring
    have hc1 : cubic z = 27 * a' * b' ^ 2 := by simp only [cubic, a', b']; ring
    have hab : a * b ^ 2 ≠ 0 := by
      intro h0; apply hz; rw [hc0]; linear_combination 27 * h0
    have hb : b ≠ 0 := by rintro hb; apply hab; rw [hb]; ring
    have heq : a' * b' ^ 2 = a * b ^ 2 := by
      have := hc; rw [hc0, hc1] at this; linear_combination this / 27
    have hb' : b' ≠ 0 := by rintro hb'; apply hab; rw [← heq, hb']; ring
    refine ⟨-Complex.log (b' / b), ?_⟩
    have e1 : Complex.exp (-(-Complex.log (b' / b))) = b' / b := by
      rw [neg_neg, Complex.exp_log (div_ne_zero hb' hb)]
    have e2 : Complex.exp (2 * -Complex.log (b' / b)) = (b / b') ^ 2 := by
      rw [show 2 * -Complex.log (b' / b) = -(2 * Complex.log (b' / b)) by ring, Complex.exp_neg,
        show 2 * Complex.log (b' / b) = ((2 : ℕ) : ℂ) * Complex.log (b' / b) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log (div_ne_zero hb' hb)]
      field_simp
    rw [e1, e2]
    have ha' : a' = a * b ^ 2 / b' ^ 2 := by field_simp; linear_combination heq
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Fin.zero_eta]
      have : (b / b') ^ 2 * a + b' / b * b = a' + b' := by rw [ha']; field_simp
      rw [this]; simp only [a', b']; ring
    · simp only [Matrix.cons_val_one, Fin.mk_one, Matrix.cons_val_zero]
      have : 2 * (b / b') ^ 2 * a - b' / b * b = 2 * a' - b' := by rw [ha']; field_simp
      rw [this]; simp only [a', b']; ring
