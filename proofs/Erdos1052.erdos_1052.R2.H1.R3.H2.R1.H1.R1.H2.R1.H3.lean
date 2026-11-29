import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1

/- p odd, so p^e is odd and 1+p^e is even; gcd(1+m, m) = 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H3 := by
  intro p e hp hp2
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
  refine ⟨⟨k + 1, by omega⟩, ?_⟩
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
