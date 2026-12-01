import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R3
-- Credit: @ProprietorIvan
-- H3 := ∀ T C : ℕ, ∀ E : Finset ℕ, E ⊆ Finset.range T → E.card + C < T →     C < (Finset.range T \ E).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H3 := by
  intro T C E hE h
  rw [Finset.card_sdiff_of_subset hE, Finset.card_range]
  omega

