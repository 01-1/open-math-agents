import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H2.R1
-- Credit: @sjortiz
-- H1 := ∀ C δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop,     C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)
-- Proof: (log p) ^ δ tends to infinity, so eventually C ≤ (log p) ^ δ; split the exponent
-- 1 + 2 δ = (1 + δ) + δ and clear the positive denominators.

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1.H1 := by
  intro C δ hδ
  have h1 : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually_ge_atTop C, eventually_gt_atTop 1] with p hp hp1
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp1)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have ha : 0 < Real.log (p : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hlog _
  have hb : 0 < Real.log (p : ℝ) ^ δ := Real.rpow_pos_of_pos hlog _
  rw [show (1 + 2 * δ) = (1 + δ) + δ by ring, Real.rpow_add hlog]
  rw [div_le_div_iff₀ (mul_pos ha hb) ha]
  calc C * (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ)
      ≤ Real.log (p : ℝ) ^ δ * (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ) := by gcongr
    _ = (p : ℝ) * (Real.log (p : ℝ) ^ (1 + δ) * Real.log (p : ℝ) ^ δ) := by ring
