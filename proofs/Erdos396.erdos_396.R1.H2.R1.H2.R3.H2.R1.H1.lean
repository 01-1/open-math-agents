import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro p n hp ⟨j,hj,hl,hc⟩
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, by simpa only [two_mul] using (Nat.lt_succ_of_le hl)⟩,
      by simpa only [two_mul] using hc⟩⟩
