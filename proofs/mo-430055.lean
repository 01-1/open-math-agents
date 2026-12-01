import OMAStatements.S_mo_430055
import Mathlib

open OMA.S_mo_430055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  have hn : ∀ i j, 0 ≤ P i j := by intro i j; dsimp [P]; split <;> norm_num
  have hr : ∀ i, (∑ j, P i j) = 1 := by intro i; fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hc : ∀ j, (∑ i, P i j) = 1 := by intro j; fin_cases j <;> norm_num [P, Fin.sum_univ_two]
  have hg : HasRightGap P := by
    refine ⟨2, by norm_num, ?_⟩
    intro f hf
    simp only [Fin.sum_univ_two] at hf
    norm_num [Fin.sum_univ_two, P] <;> nlinarith [sq_nonneg (f 0 + f 1), show f 1 = -f 0 by linarith]
  obtain ⟨d, hd, bound⟩ := h 2 (by decide) P hn hr hc hg
  let g : Fin 2 × Fin 2 → ℝ := fun x => if x.1 = x.2 then 1 else -1
  have hzero : (∑ x, g x) = 0 := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, g]
  have hh := bound g hzero
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, g, independent, P] at hh
  linarith
