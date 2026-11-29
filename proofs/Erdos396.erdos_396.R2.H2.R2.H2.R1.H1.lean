import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

/-!
# Prime divisor of a falling factorial (`Erdos396.R2.H2.R2.H2.R1.H1`)

Rewrite `n.descFactorial (k + 1)` as `∏ i ∈ range (k + 1), (n - i)` and apply
`Prime.exists_mem_finset_dvd`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp hd
  rw [Nat.descFactorial_eq_prod_range] at hd
  simpa [Nat.lt_succ_iff] using hp.prime.exists_mem_finset_dvd hd
