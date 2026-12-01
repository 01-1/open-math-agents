import OMAStatements.S_mo_334692
import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_334692

private lemma trigammaKernel_pos {t : ℝ} (ht : 0 < t) : 0 < trigammaKernel t := by
  unfold trigammaKernel
  have hexp : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
  have hexp_neg_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hnum : 0 < 1 - (1 + t) * Real.exp (-t) := by
    have h1 : (1 + t) * Real.exp (-t) < Real.exp t * Real.exp (-t) :=
      mul_lt_mul_of_pos_right (by linarith) hexp_neg_pos
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have hden : 0 < (1 - Real.exp (-t)) ^ 2 := by
    have h2 : Real.exp (-t) < 1 := by
      simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    positivity
  exact div_pos hnum hden

private lemma trigammaKernel_le_one {t : ℝ} (ht : 0 < t) : trigammaKernel t ≤ 1 := by
  unfold trigammaKernel
  have hden : 0 < (1 - Real.exp (-t)) ^ 2 := by
    have h2 : Real.exp (-t) < 1 := by
      simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    positivity
  rw [div_le_one hden]
  nlinarith [Real.add_one_le_exp (-t), Real.exp_pos (-t)]

private lemma measurable_trigammaKernel : Measurable trigammaKernel := by
  unfold trigammaKernel
  measurability

private lemma integrableOn_exp_mul_trigammaKernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * t) * trigammaKernel t) (Ioi 0) := by
  have hg : IntegrableOn (fun t => Real.exp (-x * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
  have hf : AEStronglyMeasurable (fun t => Real.exp (-x * t) * trigammaKernel t)
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      measurable_trigammaKernel
  refine hg.mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < trigammaKernel t := trigammaKernel_pos ht
  have hle : trigammaKernel t ≤ 1 := trigammaKernel_le_one ht
  have hexp : 0 < Real.exp (-x * t) := Real.exp_pos (-x * t)
  rw [Real.norm_of_nonneg (mul_nonneg hexp.le hpos.le)]
  exact mul_le_of_le_one_right hexp.le hle

private lemma trigamma_pos {x : ℝ} (hx : 0 < x) : 0 < trigamma x := by
  unfold trigamma
  have hint : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * trigammaKernel t := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    exact mul_nonneg (Real.exp_pos (-x * t)).le (trigammaKernel_pos ht).le
  exact div_pos (by linarith) hx

private lemma mul_trigamma_strictAnti {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    x₂ * trigamma x₂ < x₁ * trigamma x₁ := by
  have hx₂ : 0 < x₂ := hx₁.trans hx
  unfold trigamma
  rw [mul_div_cancel₀ _ hx₁.ne', mul_div_cancel₀ _ hx₂.ne']
  have hf₁ := integrableOn_exp_mul_trigammaKernel hx₁
  have hf₂ := integrableOn_exp_mul_trigammaKernel hx₂
  have hdiff : 0 < ∫ t in Ioi (0 : ℝ),
      (Real.exp (-x₁ * t) * trigammaKernel t - Real.exp (-x₂ * t) * trigammaKernel t) := by
    have hsub_pos : ∀ t ∈ Ioi (0 : ℝ),
        0 < Real.exp (-x₁ * t) * trigammaKernel t - Real.exp (-x₂ * t) * trigammaKernel t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hlt : Real.exp (-x₂ * t) < Real.exp (-x₁ * t) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hkt := trigammaKernel_pos ht_pos
      nlinarith
    have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => Real.exp (-x₁ * t) * trigammaKernel t -
          Real.exp (-x₂ * t) * trigammaKernel t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hsub_pos t ht).le
    rw [integral_pos_iff_support_of_nonneg_ae hae (hf₁.sub hf₂)]
    have hsupp : Ioi (0 : ℝ) ⊆ Function.support
        (fun t => Real.exp (-x₁ * t) * trigammaKernel t -
          Real.exp (-x₂ * t) * trigammaKernel t) :=
      fun t ht => (hsub_pos t ht).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi, Set.inter_eq_right.mpr hsupp]
    exact isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩
  rw [integral_sub hf₁ hf₂] at hdiff
  linarith

end OMA.S_mo_334692

theorem OMA.solution : type_of% @OMA.S_mo_334692.main := by
  intro k N α γ φ hα hγ hφ_nonneg hφ_sum S R
  have hS : 0 < S := Finset.sum_pos (fun i _ => hγ i) Finset.univ_nonempty
  refine ⟨OMA.S_mo_334692.trigamma_pos hS, ?_⟩
  constructor
  · intro h
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      have hT : ∑ j, R j = 0 := by
        by_contra hT
        have hRi : ∀ i, R i = OMA.S_mo_334692.trigamma S * (OMA.S_mo_334692.trigamma (γ i))⁻¹ *
            ∑ j, R j := by
          intro i
          have htri : OMA.S_mo_334692.trigamma (γ i) ≠ 0 :=
            (OMA.S_mo_334692.trigamma_pos (hγ i)).ne'
          have hi := h i
          field_simp [htri]
          linarith
        have hsum_eq : ∑ j, R j =
            (OMA.S_mo_334692.trigamma S * ∑ i, (OMA.S_mo_334692.trigamma (γ i))⁻¹) *
              ∑ j, R j := by
          calc ∑ j, R j
            _ = ∑ i, OMA.S_mo_334692.trigamma S * (OMA.S_mo_334692.trigamma (γ i))⁻¹ *
                ∑ j, R j := Finset.sum_congr rfl fun i _ => hRi i
            _ = (∑ i, OMA.S_mo_334692.trigamma S * (OMA.S_mo_334692.trigamma (γ i))⁻¹) *
                ∑ j, R j := by rw [← Finset.sum_mul]
            _ = (OMA.S_mo_334692.trigamma S * ∑ i, (OMA.S_mo_334692.trigamma (γ i))⁻¹) *
                ∑ j, R j := by rw [← Finset.mul_sum]
        have heq1 : 1 = OMA.S_mo_334692.trigamma S *
            ∑ i, (OMA.S_mo_334692.trigamma (γ i))⁻¹ := by
          apply mul_right_cancel₀ hT
          linarith
        have heq : (OMA.S_mo_334692.trigamma S)⁻¹ =
            ∑ i, (OMA.S_mo_334692.trigamma (γ i))⁻¹ := by
          have htriS : OMA.S_mo_334692.trigamma S ≠ 0 :=
            (OMA.S_mo_334692.trigamma_pos hS).ne'
          field_simp [htriS] at heq1 ⊢
          linarith
        have hlt_all : ∀ i : Fin (k + 1),
            (OMA.S_mo_334692.trigamma (γ i))⁻¹ <
              γ i / (S * OMA.S_mo_334692.trigamma S) := by
          intro i
          have hγS : γ i < S := by
            have hj : ∃ j : Fin (k + 1), j ≠ i := by
              by_cases hi0 : i = 0
              · exact ⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩
              · exact ⟨0, fun h0 => hi0 h0.symm⟩
            rcases hj with ⟨j, hji⟩
            have hle : γ j ≤ ∑ m ∈ Finset.univ.erase i, γ m :=
              Finset.single_le_sum (fun m _ => (hγ m).le)
                (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            have hsplit : S = γ i + ∑ m ∈ Finset.univ.erase i, γ m :=
              (Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i)).symm
            linarith [hγ j]
          have hmul := OMA.S_mo_334692.mul_trigamma_strictAnti (hγ i) hγS
          rw [inv_eq_one_div,
            div_lt_div_iff₀ (OMA.S_mo_334692.trigamma_pos (hγ i))
              (mul_pos hS (OMA.S_mo_334692.trigamma_pos hS))]
          linarith
        have hsum_lt : ∑ i, (OMA.S_mo_334692.trigamma (γ i))⁻¹ <
            ∑ i, γ i / (S * OMA.S_mo_334692.trigamma S) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt_all i
        have hsum_rhs : ∑ i, γ i / (S * OMA.S_mo_334692.trigamma S) =
            (OMA.S_mo_334692.trigamma S)⁻¹ := by
          rw [← Finset.sum_div]
          change S / (S * OMA.S_mo_334692.trigamma S) = (OMA.S_mo_334692.trigamma S)⁻¹
          rw [div_mul_eq_div_div, div_self hS.ne', one_div]
        linarith
      refine ⟨hT, fun i => ?_⟩
      have hi := h i
      rw [hT, mul_zero, sub_zero] at hi
      have hRi : R i = 0 :=
        (mul_eq_zero.mp hi).resolve_left (OMA.S_mo_334692.trigamma_pos (hγ i)).ne'
      dsimp [R] at hRi
      linarith
  · rintro (rfl | ⟨hT, hγeq⟩)
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [S, R]
    · intro i
      have hRi : R i = 0 := by
        dsimp [R]
        linarith [hγeq i]
      rw [hRi, hT, mul_zero, mul_zero, sub_zero]
