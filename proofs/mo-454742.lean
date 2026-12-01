import OMAStatements.S_mo_454742

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hne h₁ h₂ h₃ h₄
  have he : (a - c) * (x - y) = 0 := by
    linear_combination h₁ - h₂ - h₃ + h₄
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
