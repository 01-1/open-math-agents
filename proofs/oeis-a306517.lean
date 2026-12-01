import OMAStatements.S_oeis_a306517

open OMA.S_oeis_a306517

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306517.main) := by
  intro h
  have minimal := (h.1 1).2.2
  apply minimal
  refine ⟨1144, by decide, by decide, 4, by decide, ?_⟩
  decide
