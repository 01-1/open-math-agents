import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

/-!
# Step Erdos396.erdos_396.R1.H2.R2.H1

Kummer's theorem: `(centralBinom n).factorization p` is the number of carries when `n` is added
to itself in base `p`. Mathlib states it as `Nat.factorization_choose'` with the cutoff
`b = log p (n + n) + 1`; the hypothesis counts the same carries over `Icc 1 (log p (2 n))`.
-/

-- Step Erdos396.erdos_396.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  apply le_of_eq
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
  omega
