import OMAStatements.S_oeis_a088659

open OMA.S_oeis_a088659

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088659.main) := fun h => by
  have a := ((show proposedPeriod 2 = 2 by decide +kernel) ▸ (h 2 le_rfl).1).2
  exact absurd ((h 6 (by omega)).2 (show 6 ∈ tailPeriods 6 from ⟨by omega, fun k _ => by have := a (k+4); have := a (k+2); have := a k; have := ((show proposedPeriod 3 = 6 by decide +kernel) ▸ (h 3 (by omega)).1).2 k; simp +arith at *; omega⟩)) (by decide +kernel)
