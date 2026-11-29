import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1

import Mathlib.Tactic

/-!
Second reduction of the three-times-a-power step
`Erdos1160.erdos_1160.R1.H2.R1.H1`:
`g (3 * 2^(m-2)) <= g (2^m)` for every `m >= 4`.

Rather than comparing `3 * 2^(m-2)` directly with `2^m`, the step is factored
through the previous power of two:

* `H1`: `g (3 * 2^(m-2)) <= g (2^(m-1))` (the odd cofactor costs less than one
  dyadic step);
* `H2`: `g (2^(m-1)) <= g (2^m)` (the counting function does not decrease along
  powers of two).

`main` is then `le_trans`. Both hypotheses are true for large `m` (Li-Qiao,
arXiv:2610.14509v3: `g(2^m)` grows like `2^((2/27)m^3 - (4/9)m^2 + O(m))`, while a
bounded odd cofactor only contributes a factor `2^O(m)`), and neither alone gives
the step.
-/

open Filter

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1

open Erdos1160

/-- The odd cofactor costs less than one dyadic step. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → g (3 * 2 ^ (m - 2)) ≤ g (2 ^ (m - 1))

/-- The counting function does not decrease along powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → g (2 ^ (m - 1)) ≤ g (2 ^ m)

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_R1_H2_R1.H1 := by
  intro h1 h2 m hm
  exact (h1 m hm).trans (h2 m (by omega))

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1
