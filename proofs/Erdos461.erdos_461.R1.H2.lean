import OMAReductions.R_Erdos461_erdos_461_R1

-- Credit: @Haruzame0

open Erdos461 in
theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1.H2 := by
  intro n t ht
  unfold f
  apply Finset.card_pos.mpr
  exact ⟨smoothComponent t (n + 1),
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
