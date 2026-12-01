import OMAStatements.S_mo_62068
import Mathlib

open OMA.S_mo_62068

theorem OMA.solution : type_of% @OMA.S_mo_62068.main := by
  rintro ⟨s, h⟩
  letI : AddCommGroup Graph := s
  let b := (0 : Graph).right
  let f : Graph := ⟨b, b+1, by linarith, fun _ => 0, fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  have E : (f + -f).right = max f.right (-f).right := (h f (-f)).2
  rw [add_neg_cancel] at E
  have H := (le_max_left f.right (-f).right).trans_eq E.symm
  change b + 1 ≤ b at H
  linarith
