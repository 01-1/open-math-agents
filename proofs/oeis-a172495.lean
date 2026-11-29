import OMAStatements.S_oeis_a172495

-- Problem: oeis-a172495, Adams-Watters' conjecture: the denominators equal A078257.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- x(n) = n + frac(n) differs from frac(n) by an integer, and adding an integer to a rational
-- number does not change its reduced denominator.

namespace A172495Aux

open OMA.S_oeis_a172495

theorem main' (n : ℕ) (_hn : 1 ≤ n) : den n = A078257 n := by
  unfold den A078257 x
  exact Rat.natCast_add_den n (frac n)

end A172495Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a172495.main :=
  fun n hn => A172495Aux.main' n hn
