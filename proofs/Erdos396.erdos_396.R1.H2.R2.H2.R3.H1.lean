import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3

/-!
# Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H1

With `s = n % p ^ j`, `⌊2n / p^j⌋ = ⌊2s / p^j⌋ + 2 ⌊n / p^j⌋`, so each Legendre term equals
`⌊2s / p^j⌋`. As `s < p ^ j` this is at most `1`, and it is `0` unless `p ^ j ≤ 2 s`. Summing over `j`
bounds the left side by the number of `j` with `p ^ j ≤ 2 (n % p ^ j)`.
-/

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have h := Nat.div_add_mod n (p ^ j)
    have e : p ^ j * (2 * (n / p ^ j)) = 2 * (p ^ j * (n / p ^ j)) := by ring
    rw [e]
    generalize p ^ j * (n / p ^ j) = X at h ⊢
    omega
  have hdiv : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [h2n, Nat.add_mul_div_left _ _ hpj]
  have hs : n % p ^ j < p ^ j := Nat.mod_lt _ hpj
  rw [hdiv, Nat.add_sub_cancel]
  split_ifs with hc
  · have h2 : 2 * (n % p ^ j) / p ^ j < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpj]
      omega
    exact Nat.lt_succ_iff.mp h2
  · push_neg at hc
    exact (Nat.div_eq_of_lt hc).le
