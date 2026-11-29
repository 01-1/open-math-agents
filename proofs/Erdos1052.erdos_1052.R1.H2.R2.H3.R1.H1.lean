import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H1

The odd part `m = n / 2 ^ v₂(n)` is not squarefree, so some prime `r` has `r * r ∣ m`. As `m` is coprime to `2`, `r ≠ 2`; as `m ∣ n` and `n > 0`, `r ∈ n.primeFactors` and `r ^ 2 ∣ n` gives `2 ≤ n.factorization r`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hv] at hsq
  obtain ⟨r, hrp, hrr⟩ : ∃ r, r.Prime ∧ r * r ∣ ordCompl[2] n := by
    by_contra hcon
    push_neg at hcon
    exact hsq (Nat.squarefree_iff_prime_squarefree.mpr hcon)
  have hmn : ordCompl[2] n ∣ n := Nat.ordCompl_dvd n 2
  have hcop := Nat.coprime_ordCompl Nat.prime_two hn0
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ ordCompl[2] n := (dvd_mul_right 2 2).trans hrr
    have := Nat.Coprime.eq_one_of_dvd hcop h2
    omega
  have hrn : r ^ 2 ∣ n := by rw [sq]; exact hrr.trans hmn
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, (dvd_pow_self r (by norm_num)).trans hrn, hn0⟩, hr2, ?_⟩
  exact (hrp.pow_dvd_iff_le_factorization hn0).mp hrn
