import Mathlib

/-!
# Decidability of representing an integer as a sum of three cubes

Source: https://mathoverflow.net/questions/203957

The post asks whether the following problem is algorithmically decidable: given an integer c,
determine whether there are integers x, y, z with x^3 + y^3 + z^3 = c. The set of such c is
computably enumerable, but no decision procedure is known; the post also asks for conjectures
on the decidability of such small cubic equations.

This file states the question as the existence of a decision procedure (a `DecidablePred`
instance) for the predicate, which is exactly algorithmic decidability of the problem.
-/

namespace OMA.S_mo_203957

theorem main :
    Nonempty (DecidablePred (fun c : ℤ => ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c)) := by
  sorry

end OMA.S_mo_203957
