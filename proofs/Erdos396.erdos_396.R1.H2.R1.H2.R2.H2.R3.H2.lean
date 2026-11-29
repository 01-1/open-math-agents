import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H2

Termwise, with `m = p ^ j`: `2 n = 2 (n % m) + m * (2 (n / m))`, so
`2 n / m - 2 (n / m) = 2 (n % m) / m`, which is `1` when `m ≤ 2 (n % m)` and `0` otherwise
(it is below `2` because `n % m < m`). So the sum equals the carry count, and in particular is
at most it. Write the count as a sum of indicators (`Finset.card_filter`) and compare termwise.

An earlier PR for this step, #49787 (by DPS0340), was turned away by the static gate before the
reduction was merged, so its Lean was never compiled.
-/

-- Credit: @596050

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have hsplit : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  have h1 : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hm
  have hlt : 2 * (n % p ^ j) / p ^ j < 2 := by
    first
      | (rw [Nat.div_lt_iff_lt_mul hm]; omega)
      | exact Nat.div_lt_of_lt_mul (by omega)
      | (apply Nat.div_lt_of_lt_mul; omega)
  split_ifs with hc
  · rw [h1]
    omega
  · have h0 : 2 * (n % p ^ j) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1]
    omega
