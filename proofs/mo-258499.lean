import OMAStatements.S_mo_258499
import Mathlib
open OMA.S_mo_258499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258499.main) := by
  rintro ⟨r,h⟩
  have a := h 1 2 (by decide) (by decide) (1/5) (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := h 1 2 (by decide) (by decide) (1/10) (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [risk, mass, loss, Finset.sum_range_succ, Nat.choose] at a b
  rw [a] at b
  simp at b
