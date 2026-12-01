import OMAStatements.S_mo_448180

open OMA.S_mo_448180

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_448180.main := by
  decide +kernel
