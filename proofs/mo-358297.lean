import OMAStatements.S_mo_358297

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  refine ⟨?_, ⟨fun i j => !(i = 0 ∧ j = 0), ⟨0, 0, by decide⟩, by decide⟩⟩
  unfold OMA.S_mo_358297.edgeCount
  decide
