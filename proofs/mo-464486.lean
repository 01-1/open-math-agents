import OMAStatements.S_mo_464486

open OMA.S_mo_464486

theorem OMA.solution : type_of% @OMA.S_mo_464486.main := by
  constructor
  · intro yes no
    fin_cases yes <;> fin_cases no <;> decide
  · decide
