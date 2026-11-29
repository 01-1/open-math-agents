import OMAStatements.S_mo_283344
import Mathlib

open OMA.S_mo_283344.Finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  rintro ⟨h,_,_⟩
  let y (i : Fin 2) : ℝ := if i = 0 then 1 else 0
  let X (i : Fin 2) (_ : Fin 1) := y i
  let X' (i : Fin 2) (_ : Fin 1) := 2 * y i
  let a (_ : Fin 1) : ℝ := 1
  let a' (_ : Fin 1) : ℝ := 1/2
  have hy (i : Fin 2) : y i = 1 ∨ y i = 0 := by
    fin_cases i <;> norm_num [y]
  have hX : FullColumnRank X := by
    intro u v hh
    have hv := congrFun hh 0
    funext i
    fin_cases i
    simpa [fit, X, y, Fin.sum_univ_one] using hv
  have hX' : FullColumnRank X' := by
    intro u v hh
    have hv := congrFun hh 0
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    have h0 : 2 * u 0 = 2 * v 0 := by simpa [fit, X', y, Fin.sum_univ_one] using hv
    linarith
  have hf (i : Fin 2) : fit X a i = y i := by
    simp [fit, X, a]
  have hf' (i : Fin 2) : fit X' a' i = y i := by
    simp [fit, X', a']
    ring
  have hn : NormalEquation X y a := by intro j; simp [hf]
  have hn' : NormalEquation X' y a' := by intro j; simp [hf']
  have hdist : ∀ i j k, y i = y j → y j ≠ y k →
      pointDistance X i j = pointDistance X' i j ∧ pointDistance X i k < pointDistance X' i k := by
    intro i j k
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [pointDistance, X, X', y, Fin.sum_univ_one, hs]
  have hh := h 2 1 1 0 X X' y a a' hy hX hX' hn hn' hdist
  simp [residualNorm, hf, hf'] at hh