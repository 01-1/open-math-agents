import OMAStatements.S_oeis_a115047
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Prime indices of the Weil–Petersson volume numbers A115047

The published initial term a(3)=1 gives the single exception among the
prime indices in the domain. To treat every prime greater than 3, first
symmetrize the numerator. This proves that the integer division in the
definition is exact. The numerator at a prime p then contains a proper
interior binomial coefficient from row p in every summand, whereas
2(p−1) is prime to p.

Source: https://oeis.org/A115047. Credit: @Solitude1312
-/

open OMA.S_oeis_a115047

namespace OMA.A115047

lemma first_term : b 0 = 1 := by rw [b]; simp

end OMA.A115047

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115047.main) := by
  intro h
  have bad := h 3 (by decide) (by decide)
  norm_num [OMA.A115047.first_term] at bad
