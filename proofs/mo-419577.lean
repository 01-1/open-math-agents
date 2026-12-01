import OMAStatements.S_mo_419577
import Mathlib
open MeasureTheory Set OMA.S_mo_419577
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_419577.main := by
  let w := fun x : ℝ => Real.exp ((Real.log x)^2)
  refine ⟨w, by dsimp [w]; fun_prop, fun x => Real.one_le_exp (sq_nonneg _), ?_⟩
  intro p hp
  refine ⟨w, ?_, ?_⟩
  · simpa [w] using (memLp_top_const (μ := μ) (1:ℝ))
  intro h
  have hi := h.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  let t := Real.exp (-p⁻¹)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
  have hs : Ioo 0 t ⊆ Icc (0:ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.le.trans ht1⟩
  have hj := hi.mono_measure (Measure.restrict_mono hs le_rfl)
  have hk : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioo 0 t) := by
    apply hj.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hl : Real.log x < -p⁻¹ := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
    have ha : 1 < (-Real.log x) * p := by
      have := mul_lt_mul_of_pos_right hl hp
      rw [neg_mul, inv_mul_cancel₀ hp.ne'] at this
      linarith
    have hb := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ -Real.log x by linarith [inv_pos.mpr hp])
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), Real.rpow_def_of_pos hx.1,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change Real.exp _ ≤ (Real.exp _) ^ p
    rw [← Real.exp_mul, Real.exp_le_exp]
    nlinarith
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp hk
  linarith
