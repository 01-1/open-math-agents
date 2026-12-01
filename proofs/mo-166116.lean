import OMAStatements.S_mo_166116

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [u, v]
  · norm_num [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have h0 := hu 1
    have h1 := hv 1
    norm_num [u, v] at h0 h1
    have hq : q 1 = 0 := h0.resolve_left hs
    simp [hq] at h1
