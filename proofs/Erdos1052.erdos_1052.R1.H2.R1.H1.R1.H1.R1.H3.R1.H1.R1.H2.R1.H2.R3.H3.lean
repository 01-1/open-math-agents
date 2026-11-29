import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H3

Let `T` be the primes `p ∈ P` with `3 ∣ p + 1`. Then `3 ^ |T|` divides `∏ (p + 1)`, hence the left side,
hence `3 ^ e * (2 ^ (m + 1) * ∏ p)`. The second factor is coprime to `3` (as `3 ∉ P`), so
`3 ^ |T| ∣ 3 ^ e` and `|T| ≤ e`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3
-- Credit: @SulkBash

open Finset in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro m e P hP h3 heq
  have hdvd1 : 3 ^ (P.filter (fun p => 3 ∣ p + 1)).card ∣ ∏ p ∈ P, (p + 1) := by
    have h : 3 ^ (P.filter (fun p => 3 ∣ p + 1)).card ∣
        ∏ p ∈ P.filter (fun p => 3 ∣ p + 1), (p + 1) := by
      rw [← prod_const]
      exact prod_dvd_prod_of_dvd _ _ (fun p hp => (mem_filter.mp hp).2)
    exact h.trans (prod_dvd_prod_of_subset _ P _ (filter_subset _ _))
  have hdvd2 : 3 ^ (P.filter (fun p => 3 ∣ p + 1)).card ∣
      3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have h : 3 ^ (P.filter (fun p => 3 ∣ p + 1)).card ∣
        (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := dvd_mul_of_dvd_right hdvd1 _
    rw [heq] at h
    convert h using 1
    ring
  have hcop : Nat.Coprime (3 ^ (P.filter (fun p => 3 ∣ p + 1)).card)
      (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by norm_num)).pow_right _
    · apply Nat.Coprime.prod_right
      intro p hp
      refine (Nat.coprime_primes Nat.prime_three (hP p hp).1).mpr ?_
      intro h
      apply h3
      rw [h]
      exact hp
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hdvd2)
