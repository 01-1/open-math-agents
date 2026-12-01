import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1

/-!
# Reconstructing `n` from its prime factorisation

The product of `p ^ v_p(n)` over the prime factors of a nonzero `n` is `n` itself; this is
Mathlib's `Nat.prod_primeFactors_pow_factorization`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro n hn
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
