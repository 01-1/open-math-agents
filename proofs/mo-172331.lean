import OMAStatements.S_mo_172331
import Mathlib

open OMA.S_mo_172331

theorem OMA.solution : type_of% @OMA.S_mo_172331.main := by
  intro S D V _ arity F x R A h
  let R' : Interpretation S arity D := fun _ => Set.univ
  exact h R' (Set.mem_univ _)
