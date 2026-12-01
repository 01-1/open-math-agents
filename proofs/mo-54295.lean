import OMAStatements.S_mo_54295

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, vec_add]
