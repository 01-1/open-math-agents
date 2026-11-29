import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

/-! Cardinality bound by summing the extremal estimate on each member of the cover.
Follows @ppleskov's proof in PR #37139. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R2 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H2 := by
  intro N q S B hS hB
  refine (Finset.card_le_card hS).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => card_le_maxCard (hB i).1 (hB i).2)
