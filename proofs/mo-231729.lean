import OMAStatements.S_mo_231729
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  intro E H _ _ _ _ μ φ L hp hn
  rw [map_sub, L.integral_comp_comm hp, L.integral_comp_comm hn]
