import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! For each prime-factor count, use the supremum of the finite set in
Subbarao–Warren's fixed-count finiteness theorem. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun k => sSup {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}, ?_⟩
  intro n hn
  exact le_csSup (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors _).bddAbove ⟨hn, rfl⟩
