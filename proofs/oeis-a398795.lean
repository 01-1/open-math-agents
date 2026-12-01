import OMAStatements.S_oeis_a398795

open OMA.S_oeis_a398795

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  constructor
  · intro q x y hxy
    have he : meanChange q x y = ((1 + (q : ℚ)) / 4) * (y - x) := by
      simp only [meanChange, branch, Bool.false_eq_true, if_false, if_true]
      ring
    refine ⟨he, ?_⟩
    rw [he]
    constructor
    · intro h
      have hprod : (((1 + (q : ℚ)) / 4) - 1) * (y - x) = 0 := by
        rw [sub_mul, one_mul, h, sub_self]
      have hq := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy.symm)
      have hq' : (q : ℚ) = 3 := by linarith
      exact_mod_cast hq'
    · rintro rfl
      ring
  · exact ⟨4, by decide, by decide, by decide⟩
