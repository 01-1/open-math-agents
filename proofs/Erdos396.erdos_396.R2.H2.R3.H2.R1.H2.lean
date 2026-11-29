import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj hle
  have hd : 0 < p ^ j := pow_pos hp.pos j
  have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hd
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hp2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have hdiv : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  refine ⟨by omega, ?_⟩
  have hkey : p ^ j * (2 * (n / p ^ j) + 1) ≤ 2 * n := by
    calc p ^ j * (2 * (n / p ^ j) + 1) = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
      _ ≤ 2 * (p ^ j * (n / p ^ j)) + 2 * (n % p ^ j) := by omega
      _ = 2 * n := by omega
  have hkey' : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by
    rw [mul_comm]
    exact hkey
  have := (Nat.le_div_iff_mul_le hd).mpr hkey'
  omega
