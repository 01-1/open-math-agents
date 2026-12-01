import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R3.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R3.H2.R2.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1.H2
  intro q hq _ E hE
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact div_pos hE hq0

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1_H2.leaf
