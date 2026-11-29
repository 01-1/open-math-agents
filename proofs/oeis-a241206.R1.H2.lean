import OMAReductions.R_oeis_a241206_R1

theorem OMA.solution : OMA.R_oeis_a241206_R1.H2 := by
  intro n p q hp hq
  exact le_antisymm (hq.2 hp.1) (hp.2 hq.1)
