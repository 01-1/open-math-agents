import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3
-- Each p ≡ 2 mod 3 with e p odd has 3 | 1 + p^(e p); v3 of the product is the sum of the v3 of its factors.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H2 := by
  intro P e
  have h3 : ∀ p, p % 3 = 2 ∧ Odd (e p) → 1 ≤ (1 + p ^ e p).factorization 3 := by
    rintro p ⟨hp, k, hk⟩
    have hm : p ^ e p % 3 = 2 := by
      rw [Nat.pow_mod, hp, hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum fun p hp => h3 p (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
