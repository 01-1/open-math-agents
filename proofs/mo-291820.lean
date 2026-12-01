import OMAStatements.S_mo_291820

/-!
Disproof of MathOverflow 291820 (`OMA.S_mo_291820.main`):
For `0 < eps < 1`, take `mu eps = (1 - eps^2) * dirac 0 + eps^2 * dirac (-1/eps)`, and `dirac (-eps)`
otherwise. Then `mu eps` is a probability measure supported on `(-inf, 0]` with mean `-eps` and
second moment `1 -> 1 > 0` as `eps -> 0+`, yet `mu eps (0, inf) = 0` for all `eps in (0, 1)`.
-/

namespace OMA.P_mo_291820

open MeasureTheory Filter Topology

private noncomputable def mu (ε : ℝ) : Measure ℝ :=
  if 0 < ε ∧ ε < 1 then
    ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (ε ^ 2) • Measure.dirac (-1 / ε)
  else Measure.dirac (-ε)

private lemma mu_prob (ε : ℝ) : IsProbabilityMeasure (mu ε) := by
  by_cases h : 0 < ε ∧ ε < 1
  · refine ⟨?_⟩
    have h1 : 0 ≤ 1 - ε ^ 2 := by nlinarith [h.1, h.2]
    have h2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    simp only [mu, h, and_self, ↓reduceIte, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add h1 h2]
    norm_num
  · simp only [mu, h, ↓reduceIte]
    infer_instance

private lemma mu_int_id (ε : ℝ) : Integrable (fun x : ℝ => x) (mu ε) := by
  by_cases h : 0 < ε ∧ ε < 1
  · simp only [mu, h, and_self, ↓reduceIte]
    exact ((integrable_dirac (a := (0 : ℝ)) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (a := -1 / ε) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  · simp only [mu, h, ↓reduceIte]
    exact integrable_dirac enorm_lt_top

private lemma mu_int_sq (ε : ℝ) : Integrable (fun x : ℝ => x ^ 2) (mu ε) := by
  by_cases h : 0 < ε ∧ ε < 1
  · simp only [mu, h, and_self, ↓reduceIte]
    exact ((integrable_dirac (a := (0 : ℝ)) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (a := -1 / ε) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  · simp only [mu, h, ↓reduceIte]
    exact integrable_dirac enorm_lt_top

private lemma mu_mean (ε : ℝ) : ∫ x, x ∂(mu ε) = -ε := by
  by_cases h : 0 < ε ∧ ε < 1
  · simp only [mu, h, and_self, ↓reduceIte]
    have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac 0) :=
      (integrable_dirac (a := (0 : ℝ)) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (ε ^ 2) • Measure.dirac (-1 / ε)) :=
      (integrable_dirac (a := -1 / ε) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by nlinarith [h.1, h.2] : 0 ≤ 1 - ε ^ 2),
      ENNReal.toReal_ofReal (sq_nonneg ε), mul_zero, zero_add]
    field_simp [h.1.ne']
  · simp only [mu, h, ↓reduceIte, integral_dirac]

private lemma mu_sq (ε : ℝ) (h : 0 < ε ∧ ε < 1) : ∫ x, x ^ 2 ∂(mu ε) = 1 := by
  simp only [mu, h, and_self, ↓reduceIte]
  have h1 : Integrable (fun x : ℝ => x ^ 2) (ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac 0) :=
    (integrable_dirac (a := (0 : ℝ)) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ => x ^ 2) (ENNReal.ofReal (ε ^ 2) • Measure.dirac (-1 / ε)) :=
    (integrable_dirac (a := -1 / ε) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by nlinarith [h.1, h.2] : 0 ≤ 1 - ε ^ 2),
    ENNReal.toReal_ofReal (sq_nonneg ε), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]
  field_simp [h.1.ne']

theorem proof_disproof : ¬ (type_of% @OMA.S_mo_291820.main) := by
  intro hmain
  have h_hyp : ∀ ε > 0, IsProbabilityMeasure (mu ε) ∧ Integrable (fun x : ℝ => x) (mu ε) ∧
      Integrable (fun x : ℝ => x ^ 2) (mu ε) ∧ ∫ x, x ∂(mu ε) = -ε :=
    fun ε _ => ⟨mu_prob ε, mu_int_id ε, mu_int_sq ε, mu_mean ε⟩
  have h_lim : Tendsto (fun ε => ∫ x, x ^ 2 ∂(mu ε)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (mu_sq ε hε).symm
  have h_ev := hmain mu 1 h_hyp h_lim zero_lt_one
  have h_false : ∀ᶠ ε : ℝ in 𝓝[>] 0, False := by
    filter_upwards [h_ev, Ioo_mem_nhdsGT zero_lt_one] with ε hpos hε
    have hzero : mu ε (Set.Ioi 0) = 0 := by
      have h0 : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := by simp
      have hneg : (-1 / ε) ∉ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi, not_lt]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.1.le
      simp only [mu, hε.1, hε.2, and_self, ↓reduceIte, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem h0,
        Set.indicator_of_notMem hneg, smul_zero, add_zero]
    exact hpos.ne' hzero
  exact h_false.exists.elim fun _ hf => hf

end OMA.P_mo_291820

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291820.main) :=
  OMA.P_mo_291820.proof_disproof
