import OMAStatements.S_mo_378415

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by decide, ?_⟩
  intro n h1 h2
  interval_cases n <;> decide
