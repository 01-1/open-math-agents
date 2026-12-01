import OMAStatements.S_mo_134188
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134188.main) := by
  intro h
  obtain ⟨p, o, hp, ho, hrow, hcol⟩ := h 2 (by decide) !![(1 : ℝ), 1; 0, 1] (fun _ => 1)
  have a := hrow 0
  have b := hcol 0
  simp [Fin.sum_univ_two] at a b
  rw [b] at a
  simp at a
  exact ho 1 a
