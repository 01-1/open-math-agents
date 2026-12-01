import OMAStatements.S_mo_186728
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro H
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  let v : Bool → ℝ × ℝ := fun b => if b then (1/2,0) else (-1/2,0)
  let f : (Fin 1 → Bool) → ℝ × ℝ := fun x => v (x 0)
  have hd (b d : Bool) : ‖v b - v d‖ ≤ 1 := by
    cases b <;> cases d <;> norm_num [v, Prod.norm_def, Real.norm_eq_abs]
  have h := H 1 (by decide) Bool Bool (ℝ × ℝ) μ (fun _ x => x)
    (fun _ => measurable_id) iIndepFun.of_subsingleton f (measurable_of_finite f)
    Integrable.of_finite (fun _ => 1) (by simp) (by simp) (fun x i a => hd _ _) (1/4) (by norm_num)
  change μ.real {b | 1/4 < ‖v b - ∫ y, v y ∂μ‖} ≤ _ at h
  have hi : (∫ y, v y ∂μ) = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hw (b : Bool) : μ.real {b} = (2:ℝ)⁻¹ := by
      dsimp only [μ]
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]; norm_num
    rw [hw, hw]
    ext <;> norm_num [v]
  rw [hi] at h
  have hu : {b | 1/4 < ‖v b - 0‖} = Set.univ := by
    ext b
    cases b <;> norm_num [v, Prod.norm_def, Real.norm_eq_abs]
  rw [hu, measureReal_def, measure_univ, ENNReal.toReal_one] at h
  apply (not_le_of_gt (Real.exp_lt_one_iff.mpr (show -2 * (1/4 : ℝ)^2 / (∑ _ : Fin 1, (1 : ℝ)) < 0 by norm_num))) h
