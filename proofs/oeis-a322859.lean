import OMAStatements.S_oeis_a322859

-- Credit: @pmcao
-- OEIS A322859 lists a(3) = 4 and a(4) = 14. Recounting the permutations at
-- these indices gives a counterexample to the conjectured upper bound.
open OMA.S_oeis_a322859

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322859.main) := by
  intro h
  have h3 : a 3 = 4 := by decide +kernel
  have h4 : a 4 = 14 := by decide +kernel
  have bound := (h.2.1 4 (by decide)).2
  rw [h4, show 4 - 1 = 3 by decide, h3] at bound
  exact (by decide : ¬ 14 ≤ 3 * 4) bound
