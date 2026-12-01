import OMAStatements.S_mo_421926

theorem OMA.solution : type_of% @OMA.S_mo_421926.main := by
  constructor
  · decide
  · intro x y h
    have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
    have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra! hlt
      have h' : x ≤ -3 := by omega
      nlinarith
    · by_contra! hlt
      have h' : 3 ≤ x := by omega
      nlinarith
    · by_contra! hlt
      have h' : y ≤ -3 := by omega
      nlinarith
    · by_contra! hlt
      have h' : 3 ≤ y := by omega
      nlinarith
