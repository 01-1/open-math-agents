import OMAStatements.S_mo_347120
import Mathlib
open MeasureTheory Filter
theorem OMA.solution : type_of% @OMA.S_mo_347120.main := by
  intro K _ _ _ _ μ k g S hS hg hm hd hc hs f
  dsimp only
  let F := fun x y => k x y * f y
  have meas (x : K) : AEStronglyMeasurable (F x) μ := (hm x).mul f.continuous.aestronglyMeasurable
  have bound (x : K) : ∀ᵐ y ∂μ, ‖F x y‖ ≤ g y * ‖f‖ := by
    filter_upwards [hd x] with y hy
    exact (norm_mul _ _).le.trans (mul_le_mul hy (f.norm_coe_le_norm y) (norm_nonneg _) ((norm_nonneg _).trans hy))
  have cont : Continuous (fun x => ∫ y, F x y ∂μ) := by
    apply continuous_of_dominated meas bound (hg.mul_const _)
    filter_upwards [hc] with y hy
    exact hy.mul continuous_const
  have outside (x : K) (hx : x ∉ S) : (∫ y, F x y ∂μ) = 0 := by
    rw [← integral_zero K ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [hs x hx] with y hy
    simp [F, hy]
  have supp := HasCompactSupport.intro hS outside
  refine ⟨cont, supp.uniformContinuous_of_continuous cont, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hS.compl_mem_cocompact] with x hx
    exact (outside x hx).symm
  · intro x
    calc
      _ ≤ ∫ y, ‖F x y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, g y * ‖f‖ ∂μ := integral_mono_ae ((hg.mul_const _).mono' (meas x) (bound x)).norm (hg.mul_const _) (bound x)
      _ = _ := integral_mul_const _ _