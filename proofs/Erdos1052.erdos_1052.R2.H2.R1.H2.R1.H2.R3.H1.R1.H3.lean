import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H1_R1

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R3.H1.R1.H3`

Proves `0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` for every
unitary perfect number `n`, using the unitary divisor sum product formula from `R2`.
Credit: @adammcarter, @ubuwaits
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H1_R1.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact ⟨hpos, (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum⟩
