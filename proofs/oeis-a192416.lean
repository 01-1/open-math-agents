import OMAStatements.S_oeis_a192416
open OMA.S_oeis_a192416
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192416.main) := fun h => by
  have g k n (e : Nat.count Squarefree n = k) (s : Squarefree n) : Nat.nth Squarefree k = n := e ▸ Nat.nth_count s
  have := congrFun h 6
  change a 6 - a 6 % (a 6 - a 5) = a 6 at this
  simp only [a, forming, g 4 6 (by decide +kernel) (by decide +kernel), g 5 7 (by decide +kernel) (by decide +kernel),
    g 6 10 (by decide +kernel) (by decide +kernel)] at this
  exact absurd this (by decide)
