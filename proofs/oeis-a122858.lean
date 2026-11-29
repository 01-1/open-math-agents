import OMAStatements.S_oeis_a122858
import Mathlib

/-!
# A122858: the identity `-3 A122858(n) - A229616(n) + 4 A282031(n) = 0`

For `n = 0` the three values are `1`. For `n ≥ 1` the left side is
`12 * ∑ d ∣ n, d * (2 (-1)^d + w(d) + c(d))`, where `w` is the weight of period 6 of A229616 and
`c(d)` is `-2` if `3 ∣ d` and `1` otherwise. The bracket vanishes for every `d`: by the residue
of `d` modulo 6 it is `2 + 0 - 2`, `-2 + 1 + 1`, `2 - 3 + 1`, `-2 + 4 - 2`, `2 - 3 + 1`,
`-2 + 1 + 1`.
-/

open OMA.S_oeis_a122858

theorem OMA.term122858 (d : ℕ) :
    2 * (-1 : ℤ) ^ d + weight229616 d + (if d % 3 = 0 then (-2 : ℤ) else 1) = 0 := by
  have h6 : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e : (-1 : ℤ) ^ d = (-1) ^ (d % 6) := by
    conv_lhs => rw [← Nat.div_add_mod d 6]
    rw [pow_add, pow_mul]
    norm_num
  have e3 : d % 3 = (d % 6) % 3 := by omega
  rw [e, e3]
  unfold weight229616
  generalize d % 6 = r at h6
  interval_cases r <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a122858.main := by
  intro n
  unfold a A229616 A282031
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, if_pos hn]
    norm_num
  · rw [if_neg hn, if_neg hn, if_neg hn]
    have h : ∑ d ∈ n.divisors, (2 * ((-1 : ℤ) ^ d * (d : ℤ)) + weight229616 d * (d : ℤ)
        + (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      linear_combination (d : ℤ) * OMA.term122858 d
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith
