import OMAStatements.S_mo_189314
import Mathlib

open MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_189314.main := by
  intro n hn μ hμ a ha hm ⟨C, hC, h⟩
  let K : ℝ≥0∞ := μ Set.univ + ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ ((n : ℝ) / 2 + 2)) ∂μ
  have hK : K < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top μ _, hm⟩
  have hb (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
      (∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ ((n : ℝ) / 2 + 2 * ε)) ∂μ) ≤ K := by
    calc
      _ ≤ ∫⁻ x : ℝ≥0, (1 + ENNReal.ofReal ((x : ℝ) ^ ((n : ℝ) / 2 + 2))) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : (x : ℝ) ≤ 1
        · have hh := Real.rpow_le_one (show 0 ≤ (x : ℝ) from x.2) hx (show 0 ≤ (n : ℝ) / 2 + 2 * ε by positivity)
          exact le_trans (by simpa using ENNReal.ofReal_le_ofReal hh) (le_add_right (le_refl _))
        · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) (show (n : ℝ) / 2 + 2 * ε ≤ (n : ℝ) / 2 + 2 by linarith)
          exact le_trans (ENNReal.ofReal_le_ofReal hh) (le_add_left (le_refl _))
      _ = K := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        simp [K]
  have hp : 0 < C ^ 2 * a ^ 2 := by positivity
  let ε := min 1 (C ^ 2 * a ^ 2 / (K.toReal + 1))
  have he : 0 < ε := lt_min zero_lt_one (div_pos hp (by positivity))
  have he' : ε ≤ 1 := min_le_left ..
  have hh := (h ε he he').trans (hb ε he he')
  have hr := ENNReal.toReal_mono hK.ne hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hs : ε * (K.toReal + 1) ≤ C ^ 2 * a ^ 2 := by
    have ht : ε ≤ C ^ 2 * a ^ 2 / (K.toReal + 1) := min_le_right ..
    exact (le_div_iff₀ (by positivity)).mp ht
  have ht := (div_le_iff₀ he).mp hr
  nlinarith
