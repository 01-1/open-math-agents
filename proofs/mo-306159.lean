import OMAStatements.S_mo_306159
import Mathlib

open OMA.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  obtain ⟨A, B, hAB⟩ := h (Fin 3) (fun _ => 1 / 3) (fun _ => by norm_num)
    (by simp)
    ![-1, 0, 1] (fun _ => 0) ![1, -2, 1]
    (by intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> norm_num)
    (by simp [Fin.sum_univ_three])
    (by simp)
    (by simp [Fin.sum_univ_three]; norm_num)
  have e0 := hAB 0
  have e1 := hAB 1
  simp at e0 e1
