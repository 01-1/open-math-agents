import OMAStatements.S_mo_312334
import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

open OMA.S_mo_312334 in
theorem OMA.solution : type_of% @OMA.S_mo_312334.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ P Q _ _ J hJ _ K f hf hiPQ hiJ
    have key : ∀ π : Measure ((X × X) × (X × X)), IsCoupling (P.prod Q) J π →
        ENNReal.ofReal (meanGap P Q J f) ≤ K * ∫⁻ x, edist x.1 x.2 ∂π := by
      intro π ⟨h1, h2⟩
      have hi1' : Integrable f (Measure.map Prod.fst π) := by rw [h1]; exact hiPQ
      have hi2' : Integrable f (Measure.map Prod.snd π) := by rw [h2]; exact hiJ
      have e1 : ∫ x, f x ∂P.prod Q = ∫ x, f x.1 ∂π := by
        rw [← h1, integral_map measurable_fst.aemeasurable hi1'.1]
      have e2 : ∫ x, f x ∂J = ∫ x, f x.2 ∂π := by
        rw [← h2, integral_map measurable_snd.aemeasurable hi2'.1]
      have i1 : Integrable (fun x => f x.1) π :=
        (integrable_map_measure hi1'.1 measurable_fst.aemeasurable).1 hi1'
      have i2 : Integrable (fun x => f x.2) π :=
        (integrable_map_measure hi2'.1 measurable_snd.aemeasurable).1 hi2'
      unfold meanGap
      rw [e1, e2, ← integral_sub i1 i2]
      calc ENNReal.ofReal |∫ x, (f x.1 - f x.2) ∂π| = ‖∫ x, (f x.1 - f x.2) ∂π‖ₑ :=
            (Real.enorm_eq_ofReal_abs _).symm
        _ ≤ ∫⁻ x, ‖f x.1 - f x.2‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ x, K * edist x.1 x.2 ∂π := lintegral_mono fun x => by
            rw [← edist_eq_enorm_sub]
            exact hf.edist_le_mul _ _
        _ = K * ∫⁻ x, edist x.1 x.2 ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    unfold W₁
    by_cases hK : (K : ℝ≥0∞) = 0
    · have hJuniv : J Set.univ = 1 := by
        have := congrArg (fun μ : Measure X => μ Set.univ) hJ.1
        simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
          measure_univ] at this
        exact this
      have : IsFiniteMeasure J := ⟨by rw [hJuniv]; exact ENNReal.one_lt_top⟩
      have hπ0 : IsCoupling (P.prod Q) J ((P.prod Q).prod J) := by
        refine ⟨?_, ?_⟩
        · rw [Measure.map_fst_prod, hJuniv, one_smul]
        · rw [Measure.map_snd_prod, measure_univ, one_smul]
      have := key _ hπ0
      rw [hK, zero_mul] at this
      rw [hK, zero_mul]
      exact this
    · rw [ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
      exact le_iInf fun π => key π.1 π.2
  · intro h
    have hlip : LipschitzWith 2 (fun x : ℝ × ℝ => |x.1 - x.2|) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 := abs_abs_sub_abs_le_abs_sub (a.1 - a.2) (b.1 - b.2)
      have hm1 := le_max_left |a.1 - b.1| |a.2 - b.2|
      have hm2 := le_max_right |a.1 - b.1| |a.2 - b.2|
      have h2 : |a.1 - a.2 - (b.1 - b.2)| ≤ |a.1 - b.1| + |a.2 - b.2| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (a.1 - b.1), le_abs_self (a.2 - b.2)]
        · linarith [le_abs_self (a.1 - b.1), neg_abs_le (a.2 - b.2)]
      push_cast
      linarith
    obtain ⟨B, hB⟩ := h ℝ _ hlip
    set t : ℝ := 2 * (|B 0| + 1) with ht
    have htpos : 0 < t := by positivity
    set ν : Measure ℝ := Measure.dirac 0 + Measure.dirac t with hν
    set P : Measure ℝ := (2⁻¹ : ℝ≥0) • ν with hP
    have hPprob : IsProbabilityMeasure P := by
      constructor
      rw [hP, Measure.smul_apply, hν, Measure.add_apply, measure_univ, measure_univ,
        ENNReal.smul_def, smul_eq_mul, one_add_one_eq_two]
      rw [ENNReal.coe_inv two_ne_zero]
      push_cast
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    have hνprod : ν.prod ν = Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac (t, 0) +
        (Measure.dirac (0, t) + Measure.dirac (t, t)) := by
      simp only [hν, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac]
    have hsw : ν.prod ((2⁻¹ : ℝ≥0) • ν) = (2⁻¹ : ℝ≥0) • ν.prod ν := by
      rw [← Measure.prod_swap (μ := (2⁻¹ : ℝ≥0) • ν) (ν := ν), Measure.prod_smul_left,
        Measure.map_smul, Measure.prod_swap]
    have hPP : P.prod P = (2⁻¹ : ℝ≥0) • ((2⁻¹ : ℝ≥0) • ν.prod ν) := by
      rw [hP, Measure.prod_smul_left, hsw]
    have hd : ∀ a : ℝ × ℝ, Integrable (fun x : ℝ × ℝ => |x.1 - x.2|) (Measure.dirac a) :=
      fun a => integrable_dirac enorm_lt_top
    have hint : ∫ x, |x.1 - x.2| ∂(P.prod P) = t / 2 := by
      rw [hPP, integral_smul_nnreal_measure, integral_smul_nnreal_measure, hνprod,
        integral_add_measure ((hd _).add_measure (hd _)) ((hd _).add_measure (hd _)),
        integral_add_measure (hd _) (hd _), integral_add_measure (hd _) (hd _),
        integral_dirac, integral_dirac, integral_dirac, integral_dirac]
      simp only [sub_self, abs_zero, zero_sub, abs_neg, sub_zero, abs_of_pos htpos, zero_add,
        add_zero, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]
      ring
    have hdiag : Measurable (fun x : ℝ => (x, x)) := measurable_id.prodMk measurable_id
    set J : Measure (ℝ × ℝ) := Measure.map (fun x : ℝ => (x, x)) P with hJ
    have hJcoup : IsCoupling P P J := by
      refine ⟨?_, ?_⟩
      · rw [hJ, Measure.map_map measurable_fst hdiag]
        exact Measure.map_id'
      · rw [hJ, Measure.map_map measurable_snd hdiag]
        exact Measure.map_id'
    have hfc : Continuous (fun x : ℝ × ℝ => |x.1 - x.2|) := by fun_prop
    have hJint : ∫ x, |x.1 - x.2| ∂J = 0 := by
      rw [hJ, integral_map hdiag.aemeasurable hfc.aestronglyMeasurable]
      simp
    have hW : W₁ P P = 0 := by
      refine le_antisymm (iInf_le_of_le ⟨J, hJcoup⟩ ?_) bot_le
      show (∫⁻ x, edist x.1 x.2 ∂(Measure.map (fun x : ℝ => (x, x)) P)) ≤ 0
      rw [lintegral_map continuous_edist.measurable hdiag]
      simp
    have hJne : J ≠ P.prod P := by
      intro heq
      rw [← heq, hJint] at hint
      linarith
    have hiPP : Integrable (fun x : ℝ × ℝ => |x.1 - x.2|) (P.prod P) := by
      rw [hPP, hνprod]
      exact ((((hd _).add_measure (hd _)).add_measure
        ((hd _).add_measure (hd _))).smul_measure_nnreal).smul_measure_nnreal
    have hiJ : Integrable (fun x : ℝ × ℝ => |x.1 - x.2|) J := by
      rw [hJ, integrable_map_measure hfc.aestronglyMeasurable hdiag.aemeasurable]
      simp only [Function.comp_def, sub_self, abs_zero]
      exact integrable_zero _ _ _
    have := hB P P J hJcoup hJne hiPP hiJ
    rw [hW] at this
    unfold meanGap at this
    rw [hint, hJint, sub_zero, abs_of_pos (by positivity)] at this
    linarith [le_abs_self (B 0)]
