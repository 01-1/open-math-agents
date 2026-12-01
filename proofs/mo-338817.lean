import OMAStatements.S_mo_338817

/-!
# Series expansion of the posterior mean (MO 338817)

The posterior density is `weight a p y * exp (b*y)` with `a > 0`, `p ≥ 0`.  Expanding
`exp (b*y) = ∑ (b*y)^n / n!` and integrating term by term (justified by
`hasSum_integral_of_summable_integral_norm`, with the Gaussian bound
`|y|^k exp(c|y|) w(y) ≤ exp(c²/(2a)) |y|^k exp(-(a/2) y²)`) gives
`∫ y^r * posterior = ∑ b^n/n! * ∫ y^(r+n) w`.  The moments `∫ y^j w` vanish for odd `j`
(odd integrand) and equal `2 ∫_{y>0} y^j w` for even `j`, which is exactly `coefficient a p j`.
-/

namespace MO338817Proof

open OMA.S_mo_338817 MeasureTheory Set Real Filter

lemma weight_pos (a p y : ℝ) : 0 < weight a p y := by
  unfold weight
  have : 0 < 1 + y ^ 2 := by positivity
  exact mul_pos (exp_pos _) (rpow_pos_of_pos this _)

lemma weight_le (a p y : ℝ) (hp : 0 ≤ p) : weight a p y ≤ Real.exp (-a * y ^ 2) := by
  unfold weight
  have h1 : (1 + y ^ 2) ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg y]) (by linarith)
  exact mul_le_of_le_one_right (exp_pos _).le h1

lemma weight_cont (a p : ℝ) : Continuous (weight a p) := by
  unfold weight
  refine (Real.continuous_exp.comp (by fun_prop)).mul ?_
  exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))

lemma weight_neg (a p y : ℝ) : weight a p (-y) = weight a p y := by
  unfold weight; rw [neg_sq]

lemma weight_abs (a p y : ℝ) : weight a p |y| = weight a p y := by
  unfold weight; rw [sq_abs]

lemma intG (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-c * x ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hc (s := (k : ℝ))
    (by have := k.cast_nonneg (α := ℝ); linarith)).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

lemma intH (a p : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (k : ℕ) {c : ℝ} (_hc : 0 ≤ c) :
    Integrable (fun y : ℝ => |y| ^ k * Real.exp (c * |y|) * weight a p y) := by
  refine Integrable.mono' ((intG k (half_pos ha)).const_mul (Real.exp (c ^ 2 / (2 * a)))) ?_ ?_
  · exact (((continuous_abs.pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      (weight_cont a p)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    have hw := weight_le a p y hp
    have hwp := weight_pos a p y
    have key : c * |y| ≤ c ^ 2 / (2 * a) + a / 2 * y ^ 2 := by
      have ht : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [ht]
      have h0 : 0 ≤ (a * |y| - c) ^ 2 / (2 * a) := by positivity
      have e : c ^ 2 / (2 * a) + a / 2 * |y| ^ 2 - c * |y| = (a * |y| - c) ^ 2 / (2 * a) := by
        field_simp; ring
      linarith
    have hnn : 0 ≤ |y| ^ k * Real.exp (c * |y|) * weight a p y :=
      mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) hwp.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc |y| ^ k * Real.exp (c * |y|) * weight a p y
        ≤ |y| ^ k * Real.exp (c * |y|) * Real.exp (-a * y ^ 2) := by
          apply mul_le_mul_of_nonneg_left hw; positivity
      _ = |y| ^ k * Real.exp (c * |y| + -a * y ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ |y| ^ k * Real.exp (c ^ 2 / (2 * a) + -(a / 2) * y ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp (c ^ 2 / (2 * a)) * (|y| ^ k * Real.exp (-(a / 2) * y ^ 2)) := by
          rw [Real.exp_add]; ring

lemma coef_eq (a p : ℝ) (j : ℕ) : coefficient a p j = ∫ y, y ^ j * weight a p y := by
  simp only [coefficient, scaledU]
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_one_pow]
    have h1 : ∫ y, y ^ j * weight a p y = ∫ y, (fun t : ℝ => t ^ j * weight a p t) |y| := by
      congr 1; ext y; simp only [hj.pow_abs, weight_abs]
    rw [h1, integral_comp_abs (f := fun t : ℝ => t ^ j * weight a p t)]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have e1 : 2 * (((j : ℝ) + 1) / 2) - 1 = (j : ℝ) := by ring
    have e2 : ((j : ℝ) + 1) / 2 + 1 - p - ((j : ℝ) + 1) / 2 - 1 = -p := by ring
    simp only [e1, e2, Real.rpow_natCast, weight]
    ring
  · rw [hj.neg_one_pow]
    have h0 : ∫ y, y ^ j * weight a p y = 0 := by
      have h := integral_neg_eq_self (fun y : ℝ => y ^ j * weight a p y) volume
      simp only [hj.neg_pow, weight_neg, neg_mul, integral_neg] at h
      linarith
    rw [h0]; norm_num

lemma intPost (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) :
    Integrable (fun y : ℝ => weight a p y * Real.exp (b * y)) := by
  refine (intH a p ha hp 0 (abs_nonneg b)).mono'
    ((weight_cont a p).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (weight_pos a p y) (exp_pos _)), pow_zero, one_mul,
    mul_comm (weight a p y)]
  apply mul_le_mul_of_nonneg_right _ (weight_pos a p y).le
  apply Real.exp_le_exp.mpr
  calc b * y ≤ |b * y| := le_abs_self _
    _ = |b| * |y| := abs_mul b y

theorem key (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (r : ℕ) :
    HasSum (terms a p b r) (∫ y, y ^ r * (weight a p y * Real.exp (b * y))) := by
  set F : ℕ → ℝ → ℝ := fun n y => b ^ n / n.factorial * (y ^ (r + n) * weight a p y)
    with hFdef
  have hint : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k * weight a p y) := by
    intro k
    refine (intH a p ha hp k (le_refl 0)).mono'
      ((continuous_pow k).mul (weight_cont a p)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos a p y)]
    simp
  have hF : ∀ n, Integrable (F n) := fun n => (hint (r + n)).const_mul _
  have hnorm : ∀ n y, ‖F n y‖ = |y| ^ r * weight a p y * ((|b| * |y|) ^ n / n.factorial) := by
    intro n y
    simp only [hFdef]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast,
      abs_of_pos (weight_pos a p y), mul_pow, pow_add]
    ring
  have hsum : Summable fun n => ∫ y, ‖F n y‖ := by
    refine summable_of_sum_range_le (c := ∫ y, |y| ^ r * Real.exp (|b| * |y|) * weight a p y)
      (fun n => integral_nonneg fun y => norm_nonneg _) (fun N => ?_)
    rw [← integral_finsetSum _ (fun n _ => (hF n).norm)]
    refine integral_mono (integrable_finsetSum _ (fun n _ => (hF n).norm))
      (intH a p ha hp r (abs_nonneg b)) (fun y => ?_)
    simp only [hnorm]
    rw [← Finset.mul_sum]
    have hs := Real.sum_le_exp_of_nonneg (mul_nonneg (abs_nonneg b) (abs_nonneg y)) N
    have hw := weight_pos a p y
    calc |y| ^ r * weight a p y * ∑ i ∈ Finset.range N, (|b| * |y|) ^ i / i.factorial
        ≤ |y| ^ r * weight a p y * Real.exp (|b| * |y|) :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity) hw.le)
      _ = |y| ^ r * Real.exp (|b| * |y|) * weight a p y := by ring
  have hHS := hasSum_integral_of_summable_integral_norm hF hsum
  have hterms : (fun n => ∫ y, F n y) = terms a p b r := by
    funext n
    simp only [hFdef, terms, integral_const_mul, coef_eq]
  have hlim : (∫ y, ∑' n, F n y) = ∫ y, y ^ r * (weight a p y * Real.exp (b * y)) := by
    congr 1; funext y
    have h := (NormedSpace.expSeries_div_hasSum_exp (b * y : ℝ)).mul_left (y ^ r * weight a p y)
    rw [← Real.exp_eq_exp_ℝ] at h
    have hfun : (fun n => F n y) =
        fun n => y ^ r * weight a p y * ((b * y) ^ n / n.factorial) := by
      funext n
      simp only [hFdef]
      rw [mul_pow, pow_add]
      ring
    have hval : y ^ r * (weight a p y * Real.exp (b * y)) =
        y ^ r * weight a p y * Real.exp (b * y) := by ring
    rw [hfun, hval]
    exact h.tsum_eq
  rw [hterms, hlim] at hHS
  exact hHS

end MO338817Proof

open MO338817Proof OMA.S_mo_338817 in
theorem OMA.solution : type_of% @OMA.S_mo_338817.main := by
  intro x m τ σ ν hτ hσ hν s a p b posterior
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hν) hσ
  have ha : 0 < a := by
    show 0 < s ^ 2 / (2 * τ ^ 2)
    exact div_pos (pow_pos hs 2) (mul_pos two_pos (pow_pos hτ 2))
  have hp : 0 ≤ p := by
    show 0 ≤ (ν + 1) / 2
    linarith
  have h0 := key a p b ha hp 0
  have h1 := key a p b ha hp 1
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  have hpost : ∀ y, posterior y = weight a p y * Real.exp (b * y) := fun y => rfl
  simp only [hpost]
  have hpos : 0 < ∫ y, weight a p y * Real.exp (b * y) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun y => (mul_pos (weight_pos a p y) (Real.exp_pos _)).le) (intPost a p b ha hp)]
    have : Function.support (fun y => weight a p y * Real.exp (b * y)) = Set.univ := by
      ext y; simp [(weight_pos a p y).ne']
    rw [this]; simp
  rw [h0.tsum_eq, h1.tsum_eq]
  exact ⟨hpos, h0.summable, h1.summable, rfl⟩
