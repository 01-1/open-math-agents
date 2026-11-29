import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Basic facts about a unitary perfect number `n`, all from the imported reduction
`Erdos1052.erdos_1052.R2` (its divisor-sum lemmas credit Adam Carter).
* `0 < n` and the unitary divisor sum is `2 * n`: `sum_udiv_of_isUnitaryPerfect`.
* The unitary divisor sum is `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`: `sum_udiv_eq_prod`.
* `2 ∣ n`: if `n` were odd then `n.factorization 2 = 0 < 5`, so `small_two_exponent` gives
  `n = 6`, `n = 60` or `n = 90`, each of which is even.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  refine ⟨hpos, ?_, ?_⟩
  · by_contra h2
    have h0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with h | h | h <;>
      exact h2 (h ▸ by norm_num)
  · rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hsum
