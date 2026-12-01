import OMAStatements.S_arxiv_2403_19237

open MeasureTheory Set OMA.S_arxiv_2403_19237

namespace OMA.X_arxiv_2403_19237

noncomputable def mixture (a b c x y z : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y +
    ENNReal.ofReal c • Measure.dirac z

theorem mixture_prob {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : IsProbabilityMeasure (mixture a b c x y z) := by
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hs, ENNReal.ofReal_one]

theorem expected_mixture (a b c x y z : ℝ) (f : ℝ → ℝ) :
    expected (mixture a b c x y z) f =
      max a 0 * max (f x) 0 + max b 0 * max (f y) 0 + max c 0 * max (f z) 0 := by
  unfold expected mixture
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal']

end OMA.X_arxiv_2403_19237

open OMA.X_arxiv_2403_19237

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  let P := mixture (1/4) (3/20) (3/5) 2 5 7
  let Q := mixture (7/50) (6/25) (31/50) 0 4 7
  have hP : IsProbabilityMeasure P := mixture_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q := mixture_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : P ≠ Q := by
    intro he
    have hP2 : P {2} = ENNReal.ofReal (1 / 4 : ℝ) := by
      norm_num [P, mixture, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
        Set.indicator]
    have hQ2 : Q {2} = 0 := by
      norm_num [Q, mixture, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
        Set.indicator]
    rw [he, hQ2] at hP2
    have hp : 0 < ENNReal.ofReal (1 / 4 : ℝ) := by positivity
    exact hp.ne' hP2.symm
  have ha : accuracy P Q nearest = (49173 : ℝ) / 100000 := by
    norm_num [accuracy, P, Q, expected_mixture, nearest, abs_of_nonneg, abs_of_nonpos, max_def]
  have hf := (h P Q hP hQ hne).1
  rw [ha] at hf
  norm_num at hf
