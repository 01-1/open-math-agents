import OMAStatements.S_mo_291092

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_291092.main := by
  intro Ω m μ _ F X _ _ _ T hT hX t Y B A
  have hτ := hT.min_const t
  have hAeq : A = {ω | min (T ω : WithTop ℝ≥0∞) (t : WithTop ℝ≥0∞) = (t : WithTop ℝ≥0∞)} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, min_eq_right_iff, WithTop.coe_le_coe]
  have hAM : MeasurableSet[hτ.measurableSpace] A := by
    rw [hAeq]; exact hτ.measurableSet_eq' t
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hAM
  have h1 : μ[A.indicator Y | hτ.measurableSpace] =ᵐ[μ]
      A.indicator (μ[Y | hτ.measurableSpace]) := condExp_indicator hX hAM
  have h2 : μ[Y | hτ.measurableSpace] =ᵐ[μ.restrict A] μ[Y | F t] := by
    rw [hAeq]; exact condExp_stopping_time_ae_eq_restrict_eq hτ t
  have h3 : A.indicator (μ[Y | hτ.measurableSpace]) =ᵐ[μ] A.indicator (μ[Y | F t]) :=
    (ae_eq_restrict_iff_indicator_ae_eq hAm).1 h2
  exact Filter.EventuallyEq.add (Filter.EventuallyEq.refl _ _) (h1.trans h3)
