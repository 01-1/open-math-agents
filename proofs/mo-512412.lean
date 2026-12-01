import OMAStatements.S_mo_512412

open OMA.S_mo_512412

private def F0 : Mat 6 := !![0, 1, 0, 0, 0, 0; -1, 0, -1, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, -1, 0]
private def F1 : Mat 6 := !![0, -1, 1, 0, 0, 0; 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0]
private def F2 : Mat 6 := !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1; -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0]
private def F3 : Mat 6 := !![0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0]
private def Fex : Fin 4 → Mat 6 := ![F0, F1, F2, F3]

private lemma Fex_ne_zero : Fex ≠ 0 := by
  intro h
  have := congr_fun (congr_fun (congr_fun h 0) 0) 1
  norm_num [Fex, F0] at this

private lemma Fex_skew : ∀ i, (Fex i).transpose = -(Fex i) := by
  intro i
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> norm_num [Fex, F0, F1, F2, F3]

private lemma Fex_lie (A : Mat 6) (B : Mat 4)
    (h : ∀ i, A.transpose * Fex i + Fex i * A = mix B Fex i) :
    ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4) := by
  have e : ∀ (i : Fin 4) (r s : Fin 6),
      (∑ k : Fin 6, A k r * Fex i k s + ∑ k : Fin 6, Fex i r k * A k s) -
      ∑ j : Fin 4, B i j * Fex j r s = 0 := by
    intro i r s
    have hi := congr_fun (congr_fun (h i) r) s
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, mix,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hi
    exact sub_eq_zero.mpr hi
  have s0 : A 0 4 = (0 : ℂ) := by
    have eq0 := e 1 2 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s1 : B 1 2 = (0 : ℂ) := by
    have eq0 := e 1 1 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s0] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s2 : A 1 5 = -A 4 0 := by
    have eq0 := e 0 0 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s3 : A 0 3 = A 5 1 := by
    have eq0 := e 1 1 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s4 : A 5 4 = B 1 0 := by
    have eq0 := e 1 3 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s5 : A 3 4 = B 1 0 := by
    have eq0 := e 1 4 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s6 : A 2 0 = A 3 5 := by
    have eq0 := e 2 0 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s7 : A 0 1 = -A 4 3 := by
    have eq0 := e 2 1 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s8 : A 1 0 = -A 4 5 := by
    have eq0 := e 3 0 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s9 : A 2 1 = -A 5 3 := by
    have eq0 := e 3 1 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s10 : A 0 5 = A 3 2 := by
    have eq0 := e 1 2 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s1] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s11 : A 1 2 = B 1 0 := by
    have eq0 := e 2 2 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s4] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s12 : A 1 3 = B 2 0 := by
    have eq0 := e 2 3 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s0] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s13 : A 0 2 = -B 1 0 := by
    have eq0 := e 3 2 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s5] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s14 : A 4 3 = (0 : ℂ) := by
    have eq0 := e 1 1 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s7, s13] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s15 : A 4 5 = B 0 1 := by
    have eq0 := e 0 3 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s14] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s16 : B 1 0 = (0 : ℂ) := by
    have eq0 := e 0 0 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s8, s11, s15] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s17 : B 3 2 = (0 : ℂ) := by
    have eq0 := e 3 1 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s4, s7, s14, s16] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s18 : A 3 5 = (0 : ℂ) := by
    have eq0 := e 3 0 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s6, s14, s17] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s19 : A 5 3 = -B 2 3 := by
    have eq0 := e 2 2 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s13, s16] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s20 : B 2 3 = (1 / 2 : ℂ) * B 0 1 := by
    have eq0 := e 2 1 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s9, s15, s19] at eq0
    linear_combination eq0 / (-2 : ℂ)
  have s21 : B 0 1 = (0 : ℂ) := by
    have eq0 := e 2 0 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s5, s8, s15, s16, s20] at eq0
    linear_combination eq0 / (-3 / 2 : ℂ)
  have s22 : A 1 4 = -A 3 2 + A 5 2 := by
    have eq0 := e 0 2 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s23 : A 3 3 = -A 5 5 + B 1 1 := by
    have eq0 := e 1 3 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s24 : A 3 2 = -A 5 0 + B 2 1 := by
    have eq0 := e 2 0 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s25 : A 4 2 = -A 5 1 + -B 2 0 := by
    have eq0 := e 2 1 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s26 : A 1 1 = -A 4 4 + B 2 2 := by
    have eq0 := e 2 1 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s27 : A 2 2 = -A 5 5 + B 2 2 := by
    have eq0 := e 2 2 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s28 : A 4 4 = -A 0 0 + B 3 3 := by
    have eq0 := e 3 0 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s29 : A 3 1 = A 5 2 + B 3 0 := by
    have eq0 := e 3 1 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s30 : A 4 0 = -B 0 2 + B 2 0 := by
    have eq0 := e 0 0 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s12] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s31 : A 2 4 = -B 0 2 := by
    have eq0 := e 2 4 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s2, s30] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s32 : A 2 3 = -A 4 1 + -A 5 1 := by
    have eq0 := e 0 1 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s3] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s33 : A 5 2 = -B 1 3 + -A 5 1 := by
    have eq0 := e 1 2 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s3] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s34 : A 2 5 = -B 3 1 + B 2 0 := by
    have eq0 := e 3 3 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s12] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s35 : B 0 3 = (2 : ℂ) * B 2 0 + A 5 1 := by
    have eq0 := e 0 2 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s12, s25] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s36 : B 3 0 = A 5 1 + B 0 2 := by
    have eq0 := e 3 3 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s3, s31] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s37 : B 0 2 = (1 / 2 : ℂ) * A 5 1 + B 2 0 := by
    have eq0 := e 0 2 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s2, s25, s30] at eq0
    linear_combination eq0 / (2 : ℂ)
  have s38 : B 2 1 = B 1 3 + -A 5 1 := by
    have eq0 := e 2 0 1
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s29, s30, s33, s36, s37] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s39 : A 5 1 = (-2 : ℂ) * B 1 3 + (2 : ℂ) * B 2 0 := by
    have eq0 := e 0 1 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s0, s29, s31, s33, s36, s37] at eq0
    linear_combination eq0 / (-1 / 2 : ℂ)
  have s40 : A 5 0 = (0 : ℂ) := by
    have eq0 := e 1 1 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s10, s24, s29, s33, s36, s37, s38, s39] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s41 : A 3 0 = (4 : ℂ) * B 2 0 := by
    have eq0 := e 0 0 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s22, s24, s33, s35, s38, s39] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s42 : B 2 0 = B 1 3 := by
    have eq0 := e 1 0 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s22, s24, s31, s33, s37, s38, s39, s40] at eq0
    linear_combination eq0 / (-2 : ℂ)
  have s43 : B 1 3 = (0 : ℂ) := by
    have eq0 := e 3 4 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s10, s22, s24, s33, s36, s37, s38, s39, s40, s42] at eq0
    linear_combination eq0 / (-4 : ℂ)
  have s44 : B 3 1 = (0 : ℂ) := by
    have eq0 := e 3 0 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s25, s39, s41, s42, s43] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s45 : A 4 1 = (0 : ℂ) := by
    have eq0 := e 1 0 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s1, s12, s32, s39, s40, s42, s43] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s46 : B 2 2 = A 0 0 + -A 5 5 + B 1 1 := by
    have eq0 := e 2 0 3
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s23] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s47 : A 5 5 = A 0 0 := by
    have eq0 := e 1 0 2
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s11, s16, s27, s46] at eq0
    linear_combination eq0 / (-2 : ℂ)
  have s48 : B 0 0 = B 3 3 := by
    have eq0 := e 0 4 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s18, s28, s47] at eq0
    linear_combination eq0 / (-1 : ℂ)
  have s49 : B 1 1 = (2 : ℂ) * A 0 0 := by
    have eq0 := e 0 3 4
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s19, s20, s21, s23, s28, s47, s48] at eq0
    linear_combination eq0 / (1 : ℂ)
  have s50 : B 3 3 = (2 : ℂ) * A 0 0 := by
    have eq0 := e 3 1 5
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fex, F0, F1, F2, F3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply, Matrix.cons_val_fin_one] at eq0
    simp only [s26, s28, s46, s49] at eq0
    linear_combination eq0 / (-2 : ℂ)
  refine ⟨A 0 0, 2 * A 0 0, ?_, ?_⟩
  · ext r s
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases r <;> fin_cases s <;>
      simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
        s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36,
        s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50] <;>
      ring
  · ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
        s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36,
        s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50] <;>
      ring

private def d0 : Fin 6 → ℂ := fun i => if i.val < 3 then 1 else -1
private def e0 : Fin 4 → ℂ := fun i => if i.val < 2 then 1 else -1
private def A0 : Mat 6 := Matrix.diagonal d0
private def B0 : Mat 4 := Matrix.diagonal e0

private lemma A0_det_ne : A0.det ≠ 0 := by
  rw [A0, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  dsimp [d0]
  split_ifs <;> norm_num

private lemma B0_det_ne : B0.det ≠ 0 := by
  rw [B0, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  dsimp [e0]
  split_ifs <;> norm_num

private lemma A0_B0_stab : ∀ i, A0.transpose * Fex i * A0 = mix B0 Fex i := by
  have hA0T : A0.transpose = A0 := by simp [A0]
  intro i
  rw [hA0T, A0]
  ext r s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [Matrix.diagonal_apply, d0, e0, Fex, F0, F1, F2, F3, mix, B0, Fin.sum_univ_four]

private lemma A0_not_scalar : ¬ ∃ a b : ℂ, A0 = a • (1 : Mat 6) ∧ B0 = b • (1 : Mat 4) := by
  rintro ⟨a, _b, hA, _⟩
  have h0 := congr_fun (congr_fun hA 0) 0
  have h3 := congr_fun (congr_fun hA 3) 3
  simp [A0, d0] at h0 h3
  rw [← h0] at h3
  norm_num at h3

theorem OMA.solution : type_of% @OMA.S_mo_512412.main := by
  intro H
  exact A0_not_scalar (H Fex Fex_ne_zero Fex_skew Fex_lie A0 B0 A0_det_ne B0_det_ne A0_B0_stab)
