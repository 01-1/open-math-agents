import OMAStatements.S_mo_513991

open OMA.S_mo_513991

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k h₁ h₂
  interval_cases k <;> decide +kernel
