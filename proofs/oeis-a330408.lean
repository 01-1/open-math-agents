import OMAStatements.S_oeis_a330408

open OMA.S_oeis_a330408 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330408.main) := fun h => by
  have r : round (Real.sqrt 19) = 4 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19), Real.sqrt_nonneg 19]
  have := h 19 (by omega)
  rw [b, (by decide : A 19 19 = 95)] at this
  push_cast at this
  rw [r] at this
  norm_num at this
