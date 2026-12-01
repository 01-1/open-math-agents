import OMAStatements.S_mo_413026
import Mathlib

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_413026

open OMA.S_mo_413026

/-- Off the zero set of `q`, the entropy Bregman integrand is `q * klFun (p / q)`. -/
lemma bregman_eq (a b : ℝ≥0) (hb : b ≠ 0) :
    entropyBregman a b = ENNReal.ofReal ((b : ℝ) * klFun ((a : ℝ) / b)) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold entropyBregman
  rw [if_neg hb]
  congr 1
  have hd : deriv entropyDensity (b : ℝ) = Real.log b + 1 := by
    show deriv (fun t : ℝ => t * Real.log t) (b : ℝ) = _
    exact Real.deriv_mul_log hb'
  rw [hd]
  unfold entropyDensity
  rw [klFun_apply]
  by_cases ha : (a : ℝ) = 0
  · rw [ha]; simp; field_simp; ring
  · rw [Real.log_div ha hb']
    field_simp
    ring

end OMA.P_mo_413026

open OMA.S_mo_413026 OMA.P_mo_413026 in
theorem OMA.solution : type_of% @OMA.S_mo_413026.main := by
  intro α _ base p q hp hq hp1 hq1
  set P : α → ℝ≥0∞ := fun x => (p x : ℝ≥0∞) with hPdef
  set Q : α → ℝ≥0∞ := fun x => (q x : ℝ≥0∞) with hQdef
  have hPm : Measurable P := hp.coe_nnreal_ennreal
  have hQm : Measurable Q := hq.coe_nnreal_ennreal
  set μ := base.withDensity P with hμ
  set ν := base.withDensity Q with hν
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by rw [hp1]; exact ENNReal.one_ne_top)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by rw [hq1]; exact ENNReal.one_ne_top)
  have hq0 : MeasurableSet {x | q x = 0} := measurableSet_eq_fun hq measurable_const
  have hp0 : MeasurableSet {x | p x = 0} := measurableSet_eq_fun hp measurable_const
  -- the Radon–Nikodym density
  set f : α → ℝ≥0∞ := fun x => ((p x / q x : ℝ≥0) : ℝ≥0∞) with hfdef
  have hfm : Measurable f := (hp.div hq).coe_nnreal_ennreal
  set g : α → ℝ≥0∞ := fun x => if q x = 0 then P x else 0 with hgdef
  have hgm : Measurable g := Measurable.ite hq0 hPm measurable_const
  have hdecomp : μ = base.withDensity g + ν.withDensity f := by
    rw [hμ, hν, ← withDensity_mul base hQm hfm, ← withDensity_add_left hgm]
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, hgdef, hfdef, hPdef, hQdef]
    by_cases h : q x = 0
    · simp [h]
    · simp only [h, if_false, zero_add]
      rw [← ENNReal.coe_mul, mul_div_cancel₀ _ h]
  have hsing : base.withDensity g ⟂ₘ ν := by
    refine ⟨{x | q x = 0}ᶜ, hq0.compl, ?_, ?_⟩
    · rw [withDensity_apply_eq_zero' hgm.aemeasurable]
      convert measure_empty (μ := base)
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, hgdef,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx
      by_contra h
      simp [h] at hx
    · rw [compl_compl, hν, withDensity_apply_eq_zero' hQm.aemeasurable]
      convert measure_empty (μ := base)
      ext x
      simp [hQdef]
  have hrn : f =ᵐ[ν] μ.rnDeriv ν := Measure.eq_rnDeriv hfm hsing hdecomp
  set T := {x | q x = 0} ∩ {x | p x = 0}ᶜ with hTdef
  have hTm : MeasurableSet T := hq0.inter hp0.compl
  by_cases hT : base T = 0
  · -- absolutely continuous case
    have hac : μ ≪ ν := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
      rw [hν, withDensity_apply_eq_zero' hQm.aemeasurable] at hνs
      rw [hμ, withDensity_apply_eq_zero' hPm.aemeasurable]
      refine measure_mono_null (t := ({x | Q x ≠ 0} ∩ s) ∪ T) ?_ (measure_union_null hνs hT)
      rintro x ⟨hx1, hx2⟩
      by_cases h : q x = 0
      · right
        refine ⟨h, ?_⟩
        simpa [hPdef] using hx1
      · left
        exact ⟨by simpa [hQdef] using h, hx2⟩
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    rw [lintegral_congr_ae (g := fun x => ENNReal.ofReal (klFun (f x).toReal))
      (hrn.mono fun x hx => by simp only [← hx])]
    rw [hν, lintegral_withDensity_eq_lintegral_mul base hQm (by fun_prop)]
    apply lintegral_congr_ae
    have hT' : ∀ᵐ x ∂base, x ∉ T := measure_eq_zero_iff_ae_notMem.1 hT
    filter_upwards [hT'] with x hx
    simp only [Pi.mul_apply, hQdef, hfdef]
    by_cases h : q x = 0
    · have hpx : p x = 0 := by
        by_contra hp'
        exact hx ⟨h, hp'⟩
      simp [entropyBregman, h, hpx]
    · rw [bregman_eq _ _ h, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_toReal, NNReal.coe_div]
  · -- not absolutely continuous case
    have hnac : ¬ μ ≪ ν := by
      intro hac
      apply hT
      have h1 : ν T = 0 := by
        rw [hν, withDensity_apply_eq_zero' hQm.aemeasurable]
        convert measure_empty (μ := base)
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hQdef, hTdef, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx h
        simp [h] at hx
      have h2 := hac h1
      rw [hμ, withDensity_apply_eq_zero' hPm.aemeasurable] at h2
      refine measure_mono_null ?_ h2
      rintro x ⟨hx1, hx2⟩
      refine ⟨?_, ⟨hx1, hx2⟩⟩
      simpa [hPdef] using hx2
    rw [klDiv_of_not_ac hnac]
    symm
    rw [eq_top_iff]
    calc (∞ : ℝ≥0∞) = ∫⁻ x, T.indicator (fun _ => ∞) x ∂base := by
          rw [lintegral_indicator_const hTm, ENNReal.top_mul hT]
      _ ≤ ∫⁻ x, entropyBregman (p x) (q x) ∂base := lintegral_mono fun x => by
          by_cases hx : x ∈ T
          · obtain ⟨h1, h2⟩ := hx
            simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at h1 h2
            simp [Set.indicator, hTdef, h1, h2, entropyBregman]
          · simp [hx]
