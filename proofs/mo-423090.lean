import OMAStatements.S_mo_423090
import Mathlib
open OMA.S_mo_423090
private def p (x : ℝ) (i j : Fin 2) := if i = j then x else 1-x
private theorem vp (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) : Valid (p x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold p
    split <;> linarith
  · intro i j
    simp [p, eq_comm]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, p] <;> ring
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_two, p] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423090.main) := by
  intro h
  obtain ⟨Q, pos, _, col, _, row, diag⟩ := h 2 (by decide) (p (9/10)) (p (9/10)) (p (1/10)) (vp _ (by norm_num) (by norm_num)) (vp _ (by norm_num) (by norm_num)) (vp _ (by norm_num) (by norm_num))
  have h₁ := row 0 0 0
  have h₂ := col 0 0 1
  have h₃ := diag 0 0
  norm_num [Fin.sum_univ_two, p] at h₁ h₂ h₃
  linarith [pos 0 1 0 1]
