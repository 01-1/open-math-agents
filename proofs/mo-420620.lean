import OMAStatements.S_mo_420620
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

private noncomputable def density (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
private noncomputable def gauss : Measure ℝ := gaussianReal 0 1

private theorem gauss_real_interval (a b : ℝ) :
    gauss.real (Icc a b) = ∫ x in Icc a b, density x := by
  rw [Measure.real, gauss, gaussianReal_apply_eq_integral 0 (by norm_num)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))

private theorem density_continuous : Continuous density := by
  unfold density gaussianPDFReal
  fun_prop

private theorem density_positive (x : ℝ) : 0 < density x :=
  gaussianPDFReal_pos 0 1 x (by norm_num)

private theorem density_upper (x : ℝ) : density x ≤ 1 := by
  unfold density gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hl : 1 ≤ Real.sqrt (2 * Real.pi) := by
    have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith [Real.pi_gt_three]
  have he : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one₀ hp).2 hl
  exact (mul_le_mul_of_nonneg_left he (le_of_lt (inv_pos.mpr hp))).trans (by simpa using hi)

private theorem gauss_interval_bounds (a b l u : ℝ) (hab : a ≤ b)
    (hl : ∀ x ∈ Icc a b, l ≤ density x) (hu : ∀ x ∈ Icc a b, density x ≤ u) :
    l * (b-a) ≤ gauss.real (Icc a b) ∧ gauss.real (Icc a b) ≤ u * (b-a) := by
  rw [gauss_real_interval]
  have h_int : IntegrableOn density (Icc a b) volume := (integrable_gaussianPDFReal 0 1).restrict
  have hc (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc a b) volume := by
    exact integrableOn_const (by rw [Real.volume_Icc]; finiteness)
  have hi (c : ℝ) : (∫ _ in Icc a b, c) = c * (b-a) := by
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab]
    simp [mul_comm]
  constructor
  · rw [← hi l]
    apply integral_mono_ae (hc l) h_int
    exact ae_restrict_of_forall_mem measurableSet_Icc hl
  · rw [← hi u]
    apply integral_mono_ae h_int (hc u)
    exact ae_restrict_of_forall_mem measurableSet_Icc hu

private theorem derivative_ne_zero (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hmap : Measure.map f gauss = gauss) (x : ℝ) : deriv f x ≠ 0 := by
  intro hz
  letI : IsProbabilityMeasure gauss := by dsimp [gauss]; infer_instance
  let c := density x / 2
  let e := c / 2
  have hc : 0 < c := by dsimp [c]; linarith [density_positive x]
  have he : 0 < e := by dsimp [e]; positivity
  have hloc : ∀ᶠ y in 𝓝 x, c ≤ density y := by
    have hh := density_continuous.continuousAt.eventually (eventually_gt_nhds (show c < density x by dsimp [c]; linarith [density_positive x]))
    exact hh.mono (fun y hy => le_of_lt hy)
  have hder : HasDerivAt f 0 x := by simpa [hz] using (hf x).hasDerivAt
  have hsmall : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ e * |y-x| := by
    have hh := hder.isLittleO.bound he
    simpa only [smul_zero, sub_zero, Real.norm_eq_abs] using hh
  have hev : ∀ᶠ y in 𝓝 x, c ≤ density y ∧ |f y-f x| ≤ e*|y-x| := hloc.and hsmall
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp hev
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hle : ∀ y ∈ Icc (x-h) (x+h), c ≤ density y ∧ |f y-f x| ≤ e*|y-x| := by
    intro y hy
    apply hδprop
    rw [Real.dist_eq]
    have : |y-x| ≤ h := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
    dsimp [h] at *
    linarith
  let A := Icc (x-h) (x+h)
  let B := Icc (f x-e*h) (f x+e*h)
  have hsubset : A ⊆ f ⁻¹' B := by
    intro y hy
    have hy' := hle y hy
    have hyabs : |y-x| ≤ h := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
    have hb : |f y-f x| ≤ e*h := hy'.2.trans (mul_le_mul_of_nonneg_left hyabs he.le)
    have := abs_le.mp hb
    simp only [mem_preimage, B, mem_Icc]
    constructor <;> linarith
  have hmeasure : gauss.real A ≤ gauss.real B := by
    have hmono := measureReal_mono (μ := gauss) hsubset
    have hmap' : gauss (f ⁻¹' B) = gauss B := by
      rw [← Measure.map_apply hf.continuous.measurable measurableSet_Icc, hmap]
    simpa only [Measure.real, hmap'] using hmono
  have hA : c * ((x+h)-(x-h)) ≤ gauss.real A :=
    (gauss_interval_bounds _ _ c 1 (by linarith) (fun y hy => (hle y hy).1) (fun y hy => density_upper y)).1
  have hB : gauss.real B ≤ 1 * ((f x+e*h)-(f x-e*h)) :=
    (gauss_interval_bounds _ _ 0 1 (by nlinarith) (fun y hy => (density_positive y).le) (fun y hy => density_upper y)).2
  dsimp [e] at *
  nlinarith

private theorem injective_of_deriv_ne_zero (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hder : ∀ x, deriv f x ≠ 0) : Function.Injective f := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
    have : deriv f z = 0 := by rw [hdz, ← hab]; simp
    exact hder z this
  · obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_slope f hgt hf.continuous.continuousOn hf.differentiableOn
    have : deriv f z = 0 := by rw [hdz, hab]; simp
    exact hder z this

private theorem gauss_Iic_injective : Function.Injective (fun x : ℝ => gauss (Iic x)) := by
  letI : IsProbabilityMeasure gauss := by dsimp [gauss]; infer_instance
  intro a b hab
  change gauss (Iic a) = gauss (Iic b) at hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hz : gauss (Ioc a b) = 0 := by
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hlt.le) measurableSet_Iic.nullMeasurableSet (by finiteness), ← hab, tsub_self]
  have hz' : volume (Ioc a b) = 0 := (gaussianReal_absolutelyContinuous' 0 (by norm_num)) hz
  rw [Real.volume_Ioc] at hz'
  have hp : 0 < ENNReal.ofReal (b-a) := ENNReal.ofReal_pos.mpr (by linarith)
  exact (ne_of_gt hp) hz'

private theorem increasing_identity (f : ℝ → ℝ) (hf : Measurable f)
    (hmap : Measure.map f gauss = gauss) (hmono : StrictMono f) : ∀ x, f x = x := by
  intro x
  apply gauss_Iic_injective
  have hpre : f ⁻¹' Iic (f x) = Iic x := by
    ext y
    simp only [mem_preimage, mem_Iic, hmono.le_iff_le]
  have h := Measure.map_apply hf (s := Iic (f x)) measurableSet_Iic (μ := gauss)
  rw [hmap, hpre] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_420620.main := by
  intro f hf hmap
  change Measure.map f gauss = gauss at hmap
  have hder : ∀ x, deriv f x ≠ 0 := derivative_ne_zero f hf hmap
  have hinj := injective_of_deriv_ne_zero f hf hder
  rcases hf.continuous.strictMono_of_inj hinj with hmono | hanti
  · exact Or.inl (increasing_identity f hf.continuous.measurable hmap hmono)
  · right
    let g : ℝ → ℝ := fun x => -f x
    have hg : StrictMono g := hanti.neg
    have hgmap : Measure.map g gauss = gauss := by
      change Measure.map ((fun y : ℝ => -y) ∘ f) gauss = gauss
      rw [← Measure.map_map measurable_neg hf.continuous.measurable, hmap]
      simpa [gauss] using (gaussianReal_map_neg (μ := 0) (v := 1))
    have hgid := increasing_identity g (by dsimp [g]; exact hf.continuous.measurable.neg) hgmap hg
    intro x
    have := hgid x
    dsimp [g] at this
    linarith