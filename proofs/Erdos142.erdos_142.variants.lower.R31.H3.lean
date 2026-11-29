import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31
import Mathlib


theorem OMA.maxCard_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    Set.IsAPOfLengthFree.maxCard k M ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hMN), hfree, rfl⟩


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31.H3 := by
  intro k _ M N hMN
  exact OMA.maxCard_mono k hMN
