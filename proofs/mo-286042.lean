import OMAStatements.S_mo_286042
import Mathlib

namespace OMA.P_mo_286042

open scoped BigOperators

private noncomputable def p0 : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private noncomputable def P1 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 2, 1 / 2]

private noncomputable def P2 : Matrix (Fin 2) (Fin 2) ℝ := !![7 / 8, 1 / 8; 1 / 4, 3 / 4]

private lemma p0_nonneg : ∀ i : Fin 2, 0 ≤ p0 i := by
  intro i
  fin_cases i <;> simp [p0] <;> positivity

private lemma p0_sum : (∑ i : Fin 2, p0 i) = 1 := by
  simp [p0, Fin.sum_univ_two]
  norm_num

private lemma P1_nonneg : ∀ i j : Fin 2, 0 ≤ P1 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [P1] <;> positivity

private lemma P1_pos : ∀ i j : Fin 2, ∃ k : ℕ, 0 < (P1 ^ k) i j := by
  intro i j
  refine ⟨1, ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> simp [P1]

private lemma P1_rowSum : ∀ i : Fin 2, (∑ j : Fin 2, P1 i j) = 1 := by
  intro i
  fin_cases i <;> (simp [P1, Fin.sum_univ_two]; norm_num)

private lemma p0_P1 : Matrix.vecMul p0 P1 = p0 := by
  ext j
  fin_cases j <;> (simp [Matrix.vecMul, dotProduct, p0, P1, Fin.sum_univ_two]; norm_num)

private lemma P2_nonneg : ∀ i j : Fin 2, 0 ≤ P2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [P2] <;> positivity

private lemma P2_pos : ∀ i j : Fin 2, ∃ k : ℕ, 0 < (P2 ^ k) i j := by
  intro i j
  refine ⟨1, ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> simp [P2]

private lemma P2_rowSum : ∀ i : Fin 2, (∑ j : Fin 2, P2 i j) = 1 := by
  intro i
  fin_cases i <;> (simp [P2, Fin.sum_univ_two]; norm_num)

private lemma p0_P2 : Matrix.vecMul p0 P2 = p0 := by
  ext j
  fin_cases j <;> (simp [Matrix.vecMul, dotProduct, p0, P2, Fin.sum_univ_two]; norm_num)

end OMA.P_mo_286042

open OMA.P_mo_286042 in
theorem OMA.solution : type_of% @OMA.S_mo_286042.main := by
  intro h
  obtain ⟨F, hF⟩ := h 2 (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 := hF P1 p0 P1_nonneg P1_rowSum P1_pos p0_nonneg p0_sum p0_P1
  have h2 := hF P2 p0 P2_nonneg P2_rowSum P2_pos p0_nonneg p0_sum p0_P2
  set q : Fin 2 → ℝ := F p0 (fun _ => (1 : ℝ) / (2 : ℕ))
  have hsum : q 0 + q 1 = 1 := by
    have := h1.2.1
    simpa [q, Fin.sum_univ_two] using this
  have hq1 : (Matrix.vecMul q (fun i j => (1 / 2 : ℝ) * P1 i j + (1 - 1 / 2) / (2 : ℕ))) 0 = q 0 :=
    congrFun h1.2.2 0
  have hq2 : (Matrix.vecMul q (fun i j => (1 / 2 : ℝ) * P2 i j + (1 - 1 / 2) / (2 : ℕ))) 0 = q 0 :=
    congrFun h2.2.2 0
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P1, P2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hq1 hq2
  norm_num at hq1 hq2
  linarith
