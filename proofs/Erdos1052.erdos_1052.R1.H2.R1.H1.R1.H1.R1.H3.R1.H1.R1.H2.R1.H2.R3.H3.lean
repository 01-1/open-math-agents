import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3
-- Credit: @jaredwilder
-- H3 := ∀ (m e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →     (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =       2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p →     (P.filter (fun p => 3 ∣ p + 1)).card ≤ e

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H3
  intro m e P hP h3 E
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hprod' : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hval : (∏ p ∈ P, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hP p hp).1.ne_zero), Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have heq := ((hP p hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    exact h3 (heq ▸ hp)
  have hv := congrArg (fun x : ℕ => x.factorization 3) E
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hprod',
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hprod,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod (fun p (_ : p ∈ P) => Nat.succ_ne_zero p)] at hv
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, hval, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow] at hv
  norm_num at hv
  have hs : (P.filter (fun p => 3 ∣ p + 1)).card ≤ ∑ p ∈ P, (p+1).factorization 3 := by
    calc
      _ = ∑ p ∈ P.filter (fun p => 3 ∣ p + 1), (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ P.filter (fun p => 3 ∣ p + 1), (p+1).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (Finset.mem_filter.mp hp).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  omega
