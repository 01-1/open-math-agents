import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3
-- Credit: @cipherianable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3.H2 := by
  intro n hn hprod
  have h2dvd : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
    have hodd : Odd p := hprime.odd_of_ne_two hp2
    have hodd_pow : Odd (p ^ n.factorization p) := hodd.pow
    obtain ⟨k, hk⟩ := hodd_pow
    exact ⟨k + 1, by omega⟩
  have hprod_dvd : ∏ _p ∈ n.primeFactors.erase 2, (2 : ℕ) ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_dvd _ _ h2dvd
  rw [Finset.prod_const] at hprod_dvd
  have hsub_dvd : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have hpow_dvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := hprod_dvd.trans hsub_dvd
  have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
  rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega
