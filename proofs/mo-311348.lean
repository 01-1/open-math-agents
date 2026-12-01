import OMAStatements.S_mo_311348

open MeasureTheory ProbabilityTheory Set OMA.S_mo_311348
open scoped ENNReal NNReal

private theorem batches (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    batchSum (gaussianReal m v) k = gaussianReal (k * m) (k * v) := by
  induction k with
  | zero => simp [batchSum, gaussianReal_zero_var]
  | succ k ih => simp [batchSum, ih, gaussianReal_conv_gaussianReal, add_mul]

private theorem ageLaw (m : ℝ) (v x : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    siteLaw x (gaussianReal m v) S = ∑' k : ℕ,
      ENNReal.ofReal (Real.exp (-x) * (x : ℝ) ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S := by
  simp only [siteLaw, Measure.sum_apply _ hS, smul_apply, smul_eq_mul,
    poissonMeasure_singleton, batches]

private theorem primitive (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => -(Real.exp (-t) * partialExp k t))
      (Real.exp (-x) * x ^ k / k.factorial) x := by
  have hexp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  induction k with
  | zero => simpa [partialExp, Function.comp_def, Pi.neg_def] using hexp.neg
  | succ k ih =>
    have hpow := (hasDerivAt_id x).pow (k + 1)
    have h := ih.sub ((hexp.fun_mul hpow).div_const ((k + 1).factorial : ℝ))
    convert h using 1
    · ext t
      simp [partialExp, Finset.sum_range_succ]
      ring
    · simp [Nat.factorial_succ]
      field_simp
      ring

private theorem massIntegral {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫⁻ x in Ioc 0 r, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)) =
      ENNReal.ofReal (1 - Real.exp (-r) * partialExp k r) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ k / k.factorial) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 r
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (fun x _ => primitive k x) hi
  have hzero : partialExp k 0 = 1 := by
    unfold partialExp
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro j _ hj; simp [zero_pow hj]
    · simp
  rw [intervalIntegral.integral_of_le hr.le] at hcalc
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hi)]
  · rw [hcalc, hzero]; congr 1; simp; ring
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))] with x hx
    have hx0 := hx.1.le
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := by
  intro m v S hS
  refine ⟨fun x => ageLaw m v x hS, ?_⟩
  intro r hr
  let mass := fun (k : ℕ) (x : ℝ) => ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)
  let G := fun k : ℕ => gaussianReal (k * m) (k * v) S
  have hm (k : ℕ) : Measurable (mass k) := by unfold mass; fun_prop
  have phase : (∫⁻ x in Ioc 0 r, siteLaw x.toNNReal (gaussianReal m v) S) =
      ∫⁻ x in Ioc 0 r, ∑' k : ℕ, mass k x * G k := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))] with x hx
    simpa [mass, G, max_eq_left hx.1.le] using ageLaw m v x.toNNReal hS
  rw [phase, lintegral_tsum (f := fun k (x : ℝ) => mass k x * G k) (fun k => ((hm k).mul measurable_const).aemeasurable), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lintegral_mul_const _ (hm k)]
  change (ENNReal.ofReal r)⁻¹ * ((∫⁻ x in Ioc 0 r, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)) * G k) = _
  rw [massIntegral hr, ENNReal.ofReal_div_of_pos hr]
  simp [G, div_eq_mul_inv, mul_assoc, mul_comm]
