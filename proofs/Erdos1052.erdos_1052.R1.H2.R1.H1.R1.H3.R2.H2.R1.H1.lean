import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  change ∀ p : ℕ, p.Prime → 3 ≤ p →
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1)

  intro p hp hp3
  have hp2 : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hn : 1 + p ≠ 0 := by omega
  have hdiv2 : 2 ∣ 1 + p := by omega
  have hval1 : 1 ≤ (1+p).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp
      (by simpa using hdiv2)
  refine ⟨hval1, ?_, ?_⟩
  · intro h4
    have hdiv4 : 2 ^ 2 ∣ 1+p := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hdiv4
  · intro h4
    have hnot4 : ¬ 2 ^ 2 ∣ 1 + p := by
      intro hdiv4
      have hdiv4' : 4 ∣ 1+p := by simpa using hdiv4
      omega
    have hlt : (1 + p).factorization 2 < 2 := by
      by_contra h
      have hd : 2 ^ 2 ∣ 1 + p := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mpr (by omega)
      exact hnot4 hd
    omega
