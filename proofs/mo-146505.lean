import OMAStatements.S_mo_146505

open OMA.S_mo_146505 Real MeasureTheory Finset

namespace MO146505Disproof

private noncomputable def r : ℝ := 1 / 10
private noncomputable def ω : ℝ := 5 * Real.pi / 4

private noncomputable def P (t : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos (Real.pi * t) + r ^ 2)

private noncomputable def K (t : ℝ) : ℝ :=
  1000 + 100 * Real.cos (ω * t) + P t

private lemma r_pos : 0 < r := by norm_num [r]
private lemma r_lt_one : r < 1 := by norm_num [r]
private lemma r_pow_pos (n : ℕ) : 0 < r ^ (n + 1) := pow_pos r_pos _

private lemma intable {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
  hf.intervalIntegrable (-1) 1

private lemma intableC {f : ℝ → ℂ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
  hf.intervalIntegrable (-1) 1

private lemma sq_le_sq_of_abs_le {x c : ℝ} (hc : 0 ≤ c) (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  have h1 : |x| ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg x]
  rwa [sq_abs] at h1

private lemma P_denom_pos (t : ℝ) : 0 < 1 - 2 * r * Real.cos (Real.pi * t) + r ^ 2 := by
  have h := Real.cos_le_one (Real.pi * t)
  norm_num [r]
  linarith

private lemma K_smooth : ContDiff ℝ ⊤ K := by
  unfold K P
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ => (1000 : ℝ) + 100 * Real.cos (ω * t)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ => (1 - r ^ 2) / (1 - 2 * r * Real.cos (Real.pi * t) + r ^ 2)) := by
    refine contDiff_const.div ?_ (fun t => (P_denom_pos t).ne')
    exact (contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add contDiff_const
  exact h1.add h2

private lemma K_even (t : ℝ) : K (-t) = K t := by
  simp [K, P, mul_neg, Real.cos_neg]

private lemma K_pos (t : ℝ) : 0 < K t := by
  unfold K P
  have h1 : -1 ≤ Real.cos (ω * t) := Real.neg_one_le_cos _
  have h2 : 0 < (1 - r ^ 2) / (1 - 2 * r * Real.cos (Real.pi * t) + r ^ 2) :=
    div_pos (by norm_num [r]) (P_denom_pos t)
  linarith

private lemma P_hasSum (t : ℝ) :
    HasSum (fun n : ℕ => 2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * t))
      (P t - 1) := by
  set θ : ℝ := Real.pi * t
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hznorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact r_lt_one
  have hz_ne : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hznorm
    exact lt_irrefl _ hznorm
  have hgeom : HasSum (fun n : ℕ => z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    have h0 := hasSum_geometric_of_norm_lt_one hznorm
    simpa [pow_succ'] using h0.mul_left z
  have hgeom2 : HasSum (fun n : ℕ => (2 : ℂ) * z ^ (n + 1)) ((2 : ℂ) * (z * (1 - z)⁻¹)) :=
    hgeom.mul_left 2
  have hre := Complex.reCLM.hasSum hgeom2
  have hzre : z.re = r * Real.cos θ := by
    simp only [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul]
  have hzim : z.im = r * Real.sin θ := by
    simp only [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add]
  have hterm : ∀ n : ℕ, Complex.reCLM ((2 : ℂ) * z ^ (n + 1)) =
      2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * t) := by
    intro n
    simp only [Complex.reCLM_apply, z, mul_pow, ← Complex.exp_nat_mul]
    have hmul : (2 : ℂ) * ((r : ℂ) ^ (n + 1) * Complex.exp (↑(n + 1) * (↑θ * Complex.I))) =
        (((2 * r ^ (n + 1) : ℝ) : ℂ)) * Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      push_cast
      ring_nf
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, θ, mul_assoc]
  have hrhs : Complex.reCLM ((2 : ℂ) * (z * (1 - z)⁻¹)) = P t - 1 := by
    simp only [Complex.reCLM_apply]
    have hEq : (2 : ℂ) * (z * (1 - z)⁻¹) = (1 + z) / (1 - z) - 1 := by
      field_simp [hz_ne]
      ring
    rw [hEq, Complex.sub_re, Complex.one_re, Complex.div_re]
    have hnormSq : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hzre, hzim]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - r ^ 2 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.add_im, Complex.sub_im, Complex.one_im, hzre, hzim]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hnormSq, ← add_div, hnum]
    rfl
  convert hre using 1
  · ext n
    exact (hterm n).symm
  · exact hrhs.symm

private lemma intervalIntegral_tsum_of_bound {F : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hF_cont : ∀ n, Continuous (F n)) (hu : Summable u)
    (hbound : ∀ n x, x ∈ Set.Icc (-1 : ℝ) 1 → ‖F n x‖ ≤ u n) :
    ∫ x in (-1 : ℝ)..1, (∑' n, F n x) = ∑' n, ∫ x in (-1 : ℝ)..1, F n x := by
  have hhas : HasSum (fun n => ∫ x in (-1 : ℝ)..1, F n x) (∫ x in (-1 : ℝ)..1, ∑' n, F n x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => u n)
      (fun n => (hF_cont n).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro n
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact hbound n x ⟨hx.1.le, hx.2⟩
    · filter_upwards with _ _
      exact hu
    · exact intervalIntegrable_const
    · filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact (Summable.of_norm_bounded hu (fun n => hbound n x ⟨hx.1.le, hx.2⟩)).hasSum
  exact hhas.tsum_eq.symm

private lemma integral_sq_eq_zero_iff {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (-1 : ℝ)..1, f x ^ 2) = 0 ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = 0 := by
  constructor
  · intro hzero x₀ hx₀
    by_contra hne
    have hc : 0 < f x₀ ^ 2 := sq_pos_of_ne_zero hne
    have hcont2 : Continuous (fun x => f x ^ 2) := hf.pow 2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt (f x₀ ^ 2 / 2) (by linarith)
    set a : ℝ := max (-1) (x₀ - δ / 2)
    set b : ℝ := min 1 (x₀ + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      rcases hx₀ with ⟨hx1, hx2⟩
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have ha1 : -1 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hnonneg : ∀ x, 0 ≤ f x ^ 2 := fun x => sq_nonneg (f x)
    have hI1 : 0 ≤ ∫ x in (-1 : ℝ)..a, f x ^ 2 :=
      intervalIntegral.integral_nonneg ha1 (fun x _ => hnonneg x)
    have hI3 : 0 ≤ ∫ x in b..1, f x ^ 2 :=
      intervalIntegral.integral_nonneg hb1 (fun x _ => hnonneg x)
    have hI2 : (f x₀ ^ 2 / 2) * (b - a) ≤ ∫ x in a..b, f x ^ 2 := by
      have hle : ∫ x in a..b, (f x₀ ^ 2 / 2) ≤ ∫ x in a..b, f x ^ 2 := by
        refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (hcont2.intervalIntegrable _ _) fun x hx => ?_
        have hdist : dist x x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : x₀ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
          have h2 : x ≤ x₀ + δ / 2 := hx.2.trans (min_le_right _ _)
          constructor <;> linarith
        have hval := hball hdist
        rw [Real.dist_eq, abs_lt] at hval
        linarith
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := volume) (-1) a) (hcont2.intervalIntegrable (μ := volume) a b)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := volume) (-1) b) (hcont2.intervalIntegrable (μ := volume) b 1)
    have hpos : 0 < (f x₀ ^ 2 / 2) * (b - a) := by nlinarith
    linarith
  · intro h
    have heq : ∫ x in (-1 : ℝ)..1, f x ^ 2 = ∫ _x in (-1 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simp [h x hx]
    simpa using heq

private lemma integral_sq_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    obtain ⟨x, hx, hfx⟩ := hne
    exact hfx ((integral_sq_eq_zero_iff hf).mp h0.symm x hx)
  · exact hpos

private lemma integral_cauchy_schwarz {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    (∫ x in (-1 : ℝ)..1, g x * h x) ^ 2 ≤
      (∫ x in (-1 : ℝ)..1, g x ^ 2) * (∫ x in (-1 : ℝ)..1, h x ^ 2) := by
  set A := ∫ x in (-1 : ℝ)..1, g x ^ 2
  set B := ∫ x in (-1 : ℝ)..1, g x * h x
  set C := ∫ x in (-1 : ℝ)..1, h x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hg0 := (integral_sq_eq_zero_iff hg).mp hA0.symm
    have hB0 : B = 0 := by
      have : ∫ x in (-1 : ℝ)..1, g x * h x = ∫ _x in (-1 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        simp [hg0 x hx]
      simpa [B] using this
    rw [hB0, ← hA0]
    simp
  · set t := -B / A
    have hq : 0 ≤ ∫ x in (-1 : ℝ)..1, (t * g x + h x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    have hexp : (∫ x in (-1 : ℝ)..1, (t * g x + h x) ^ 2) = t ^ 2 * A + 2 * t * B + C := by
      have h1 : ∀ x, (t * g x + h x) ^ 2 = (t ^ 2 * g x ^ 2 + 2 * t * (g x * h x)) + h x ^ 2 :=
        fun x => by ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
        intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hexp] at hq
    have hsimp : t ^ 2 * A + 2 * t * B + C = C - B ^ 2 / A := by
      dsimp only [t]
      field_simp [hApos.ne']
      ring
    rw [hsimp] at hq
    have : B ^ 2 / A ≤ C := by linarith
    have := (div_le_iff₀ hApos).mp this
    linarith

private lemma integral_odd_eq_zero {h : ℝ → ℝ} (hodd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, h (-x) = -h x) :
    ∫ x in (-1 : ℝ)..1, h x = 0 := by
  have h1 : (∫ x in (-1 : ℝ)..1, h (-x)) = ∫ x in (-1 : ℝ)..1, h x := by
    rw [intervalIntegral.integral_comp_neg]
    norm_num
  have h2 : (∫ x in (-1 : ℝ)..1, h (-x)) = ∫ x in (-1 : ℝ)..1, -h x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact hodd x hx
  rw [intervalIntegral.integral_neg] at h2
  linarith

private lemma integral_cos_mul {a : ℝ} (ha : a ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.cos (a * y) = 2 * Real.sin a / a := by
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => Real.sin (a * x) / a) (Real.cos (a * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun x => a * x) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    have h2 := (Real.hasDerivAt_sin (a * y)).comp y h1
    have h3 : HasDerivAt (fun x => Real.sin (a * x) / a) (Real.cos (a * y) * a / a) y :=
      h2.div_const a
    rwa [mul_div_cancel_right₀ _ ha] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intable (by fun_prop))]
  simp [Real.sin_neg]
  ring

private lemma integral_cos_nat_pi (n : ℕ) :
    ∫ y in (-1 : ℝ)..1, Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) = 0 := by
  have ha : (((n + 1 : ℕ) : ℝ) * Real.pi) ≠ 0 := by positivity
  rw [integral_cos_mul ha, Real.sin_nat_mul_pi]
  simp

private lemma integral_cos_mul_cos_nat_pi (m n : ℕ) :
    ∫ y in (-1 : ℝ)..1,
      Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * y) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) = if m = n then 1 else 0 := by
  have htrig : ∀ y : ℝ,
      Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * y) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) =
      (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi * y) +
       Real.cos (((m + n + 2 : ℕ) : ℝ) * Real.pi * y)) / 2 := by
    intro y
    have h1 : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi * y) =
        (((m + 1 : ℕ) : ℝ) * Real.pi * y) - (((n + 1 : ℕ) : ℝ) * Real.pi * y) := by ring
    have h2 : (((m + n + 2 : ℕ) : ℝ) * Real.pi * y) =
        (((m + 1 : ℕ) : ℝ) * Real.pi * y) + (((n + 1 : ℕ) : ℝ) * Real.pi * y) := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop))]
  have hsum : ∫ y in (-1 : ℝ)..1, Real.cos (((m + n + 2 : ℕ) : ℝ) * Real.pi * y) = 0 := by
    simpa [Nat.add_assoc] using integral_cos_nat_pi (m + n + 1)
  rw [hsum, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp [intervalIntegral.integral_const]
  · simp only [if_neg hmn]
    have ha : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by
      refine mul_ne_zero ?_ Real.pi_ne_zero
      intro heq
      have h1 : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := sub_eq_zero.mp heq
      have h2 : m + 1 = n + 1 := Nat.cast_injective h1
      exact hmn (Nat.succ.inj h2)
    rw [integral_cos_mul ha]
    have hsin : Real.sin ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
      have hcast : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) =
          ((((m + 1 : ℤ) - (n + 1 : ℤ) : ℤ) : ℝ) * Real.pi) := by push_cast; ring
      rw [hcast, Real.sin_int_mul_pi]
    rw [hsin]
    simp

private lemma integral_sin_mul_sin_nat_pi (m n : ℕ) :
    ∫ y in (-1 : ℝ)..1,
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * y) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y) = if m = n then 1 else 0 := by
  have htrig : ∀ y : ℝ,
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * y) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y) =
      (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi * y) -
       Real.cos (((m + n + 2 : ℕ) : ℝ) * Real.pi * y)) / 2 := by
    intro y
    have h1 : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi * y) =
        (((m + 1 : ℕ) : ℝ) * Real.pi * y) - (((n + 1 : ℕ) : ℝ) * Real.pi * y) := by ring
    have h2 : (((m + n + 2 : ℕ) : ℝ) * Real.pi * y) =
        (((m + 1 : ℕ) : ℝ) * Real.pi * y) + (((n + 1 : ℕ) : ℝ) * Real.pi * y) := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (intable (by fun_prop)) (intable (by fun_prop))]
  have hsum : ∫ y in (-1 : ℝ)..1, Real.cos (((m + n + 2 : ℕ) : ℝ) * Real.pi * y) = 0 := by
    simpa [Nat.add_assoc] using integral_cos_nat_pi (m + n + 1)
  rw [hsum, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp [intervalIntegral.integral_const]
  · simp only [if_neg hmn]
    have ha : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by
      refine mul_ne_zero ?_ Real.pi_ne_zero
      intro heq
      have h1 : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := sub_eq_zero.mp heq
      have h2 : m + 1 = n + 1 := Nat.cast_injective h1
      exact hmn (Nat.succ.inj h2)
    rw [integral_cos_mul ha]
    have hsin : Real.sin ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
      have hcast : ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi) =
          ((((m + 1 : ℤ) - (n + 1 : ℤ) : ℤ) : ℝ) * Real.pi) := by push_cast; ring
      rw [hcast, Real.sin_int_mul_pi]
    rw [hsin]
    simp

private lemma bessel_sin_finset {g : ℝ → ℝ} (hg : Continuous g) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∫ y in (-1 : ℝ)..1, g y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, g y ^ 2 := by
  set β : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, g y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set S : ℝ → ℝ := fun y => ∑ n ∈ Finset.range N, β n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hS_cont : Continuous S := continuous_finsetSum _ fun n _ => by fun_prop
  have hnonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, (g y - S y) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hcross : ∫ y in (-1 : ℝ)..1, g y * S y = ∑ n ∈ Finset.range N, β n ^ 2 := by
    have h1 : ∀ y, g y * S y = ∑ n ∈ Finset.range N, β n * (g y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) := by
      intro y
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, sq]
    · intro n _
      exact intable (by fun_prop)
  have hSsq : ∫ y in (-1 : ℝ)..1, S y ^ 2 = ∑ n ∈ Finset.range N, β n ^ 2 := by
    have h1 : ∀ y, S y ^ 2 = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (β m * β n) * (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * y) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) := by
      intro y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin_nat_pi, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_ite_eq, if_pos hm, sq]
      · intro n _
        exact intable (by fun_prop)
    · intro m _
      exact intable (continuous_finsetSum _ fun n _ => by fun_prop)
  have hexp : (∫ y in (-1 : ℝ)..1, (g y - S y) ^ 2) =
      (∫ y in (-1 : ℝ)..1, g y ^ 2) - 2 * (∫ y in (-1 : ℝ)..1, g y * S y) +
      (∫ y in (-1 : ℝ)..1, S y ^ 2) := by
    have h1 : ∀ y, (g y - S y) ^ 2 = (g y ^ 2 - 2 * (g y * S y)) + S y ^ 2 := fun y => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_sub (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_const_mul]
  rw [hexp, hcross, hSsq] at hnonneg
  linarith

private lemma abs_integral_mul_trig_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖f y‖ ≤ M)
    (t : ℝ → ℝ) (ht : ∀ y, |t y| ≤ 1) :
    |∫ y in (-1 : ℝ)..1, f y * t y| ≤ 2 * M := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    (a := (-1 : ℝ)) (b := 1) (f := fun y => f y * t y)
    fun y hy => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      rw [norm_mul, Real.norm_eq_abs]
      calc ‖f y‖ * |t y| ≤ M * 1 :=
            mul_le_mul (hM y ⟨hy.1.le, hy.2⟩) (ht y) (abs_nonneg _)
              (le_trans (norm_nonneg _) (hM y ⟨hy.1.le, hy.2⟩))
        _ = M := mul_one M
  rw [Real.norm_eq_abs] at hle
  have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [h2] at hle
  linarith

private lemma integralOp_K_eq (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    integralOp K f x =
      1001 * (∫ y in (-1 : ℝ)..1, f y) +
      100 * (Real.cos (ω * x) * (∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y)) +
             Real.sin (ω * x) * (∫ y in (-1 : ℝ)..1, f y * Real.sin (ω * y))) +
      ∑' n : ℕ, 2 * r ^ (n + 1) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
          (∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) +
         Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
          (∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y))) := by
  unfold integralOp K
  have hPsum : ∀ y : ℝ, P (x - y) =
      1 + ∑' n : ℕ, 2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y)) := by
    intro y
    have h := (P_hasSum (x - y)).tsum_eq
    linarith
  have hsplit : ∀ y : ℝ,
      (1000 + 100 * Real.cos (ω * (x - y)) + P (x - y)) * f y =
      (1001 * f y +
       (100 * Real.cos (ω * x) * (f y * Real.cos (ω * y)) +
        100 * Real.sin (ω * x) * (f y * Real.sin (ω * y)))) +
      ∑' n : ℕ, (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y := by
    intro y
    rw [hPsum y, mul_sub, Real.cos_sub, add_mul, add_mul, add_mul, ← tsum_mul_right]
    ring
  simp_rw [hsplit]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hsum_u : Summable (fun n : ℕ => 2 * r ^ (n + 1) * M) := by
    have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by
      simpa [pow_succ'] using hg.mul_left r
    simpa [mul_assoc] using (hg1.mul_left 2).mul_right M
  have htsum_cont : Continuous (fun y =>
      ∑' n : ℕ, (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y) := by
    have hEq : (fun y => ∑' n : ℕ, (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y) =
        fun y => (P (x - y) - 1) * f y := by
      ext y
      rw [tsum_mul_right, (P_hasSum (x - y)).tsum_eq]
    rw [hEq]
    have hPcont : Continuous P := by
      unfold P
      exact continuous_const.div (by fun_prop) (fun t => (P_denom_pos t).ne')
    exact ((hPcont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul hf
  rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable htsum_cont),
    intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
    intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have htsum_int :
      (∫ y in (-1 : ℝ)..1,
        ∑' n : ℕ, (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y) =
      ∑' n : ℕ, ∫ y in (-1 : ℝ)..1,
        (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y := by
    refine intervalIntegral_tsum_of_bound (u := fun n => 2 * r ^ (n + 1) * M)
      (fun n => by fun_prop) hsum_u ?_
    intro n y hy
    have hrn := r_pow_pos n
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ (n + 1))]
    have hc : ‖Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hfy : ‖f y‖ ≤ M := hM y hy
    calc 2 * r ^ (n + 1) * ‖Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))‖ * ‖f y‖
        ≤ 2 * r ^ (n + 1) * 1 * M := by gcongr
      _ = 2 * r ^ (n + 1) * M := by ring
  rw [htsum_int]
  have hterm_eq : ∀ n : ℕ,
      (∫ y in (-1 : ℝ)..1,
        (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y) =
      2 * r ^ (n + 1) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
          (∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) +
         Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
          (∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y))) := by
    intro n
    have hcos : ∀ y : ℝ,
        (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - y))) * f y =
        (2 * r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) *
          (f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) +
        (2 * r ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) *
          (f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) := by
      intro y
      rw [mul_sub, Real.cos_sub]
      ring
    simp_rw [hcos]
    rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm_eq]
  ring

private lemma inner_K_eq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (-1 : ℝ)..1, f x * integralOp K f x) =
      1001 * (∫ y in (-1 : ℝ)..1, f y) ^ 2 +
      100 * ((∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y)) ^ 2 +
             (∫ y in (-1 : ℝ)..1, f y * Real.sin (ω * y)) ^ 2) +
      ∑' n : ℕ, 2 * r ^ (n + 1) *
        ((∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) ^ 2 +
         (∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) ^ 2) := by
  set a0 := ∫ y in (-1 : ℝ)..1, f y
  set cw := ∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y)
  set sw := ∫ y in (-1 : ℝ)..1, f y * Real.sin (ω * y)
  set cn : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set sn : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have h1 : ∀ x : ℝ, f x * integralOp K f x =
      (1001 * a0 * f x +
       (100 * cw * (f x * Real.cos (ω * x)) +
        100 * sw * (f x * Real.sin (ω * x)))) +
      ∑' n : ℕ, 2 * r ^ (n + 1) *
        (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) +
         sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))) := by
    intro x
    rw [integralOp_K_eq f hf x, mul_add, mul_add, ← tsum_mul_left]
    congr 1
    · ring
    · refine tsum_congr fun n => by ring
  simp_rw [h1]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hcn_bound : ∀ n, |cn n| ≤ 2 * M := fun n =>
    abs_integral_mul_trig_le hM _ (fun _ => Real.abs_cos_le_one _)
  have hsn_bound : ∀ n, |sn n| ≤ 2 * M := fun n =>
    abs_integral_mul_trig_le hM _ (fun _ => Real.abs_sin_le_one _)
  have hsum_u : Summable (fun n : ℕ => 2 * r ^ (n + 1) * (4 * M ^ 2)) := by
    have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by
      simpa [pow_succ'] using hg.mul_left r
    simpa [mul_assoc] using (hg1.mul_left 2).mul_right (4 * M ^ 2)
  have hterm_bound : ∀ n x, x ∈ Set.Icc (-1 : ℝ) 1 →
      ‖2 * r ^ (n + 1) *
        (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) +
         sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)))‖ ≤
      2 * r ^ (n + 1) * (4 * M ^ 2) := by
    intro n x hx
    have hrn := r_pow_pos n
    have h2r : 0 ≤ 2 * r ^ (n + 1) := by linarith
    rw [norm_mul, Real.norm_of_nonneg h2r]
    gcongr
    have hfx : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    have h1' : |cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x))| ≤ 2 * M ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |cn n| * (|f x| * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|)
          ≤ (2 * M) * (M * 1) := by gcongr; exact hcn_bound n; exact Real.abs_cos_le_one _
        _ = 2 * M ^ 2 := by ring
    have h2' : |sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))| ≤ 2 * M ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |sn n| * (|f x| * |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)|)
          ≤ (2 * M) * (M * 1) := by gcongr; exact hsn_bound n; exact Real.abs_sin_le_one _
        _ = 2 * M ^ 2 := by ring
    rw [Real.norm_eq_abs]
    linarith [abs_add_le (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)))
      (sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)))]
  have htsum_cont : ContinuousOn (fun x => ∑' n : ℕ, 2 * r ^ (n + 1) *
      (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) +
       sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)))) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (u := fun n => 2 * r ^ (n + 1) * (4 * M ^ 2))
      (fun n => (by fun_prop : Continuous _).continuousOn) hsum_u hterm_bound
  have htsum_intable : IntervalIntegrable (fun x => ∑' n : ℕ, 2 * r ^ (n + 1) *
      (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) +
       sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)))) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_add (intable (by fun_prop)) htsum_intable,
    intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
    intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral_tsum_of_bound (u := fun n => 2 * r ^ (n + 1) * (4 * M ^ 2))
    (fun n => by fun_prop) hsum_u hterm_bound]
  have hterm_int : ∀ n : ℕ,
      (∫ x in (-1 : ℝ)..1, 2 * r ^ (n + 1) *
        (cn n * (f x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) +
         sn n * (f x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)))) =
      2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2) := by
    intro n
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm_int]
  ring

private lemma K_spd : IsStrictlyPositiveDefinite K := by
  intro f hf hne
  rw [inner_K_eq f hf]
  set a0 := ∫ y in (-1 : ℝ)..1, f y
  set cw := ∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y)
  set sw := ∫ y in (-1 : ℝ)..1, f y * Real.sin (ω * y)
  set cn : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set sn : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2) := fun n => by
    have := r_pow_pos n; positivity
  have hsummable : Summable (fun n : ℕ => 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2)) := by
    have hbound : ∀ n : ℕ, 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2) ≤
        2 * r ^ (n + 1) * (8 * M ^ 2) := by
      intro n
      have hcn : |cn n| ≤ 2 * M := abs_integral_mul_trig_le hM _ (fun _ => Real.abs_cos_le_one _)
      have hsn : |sn n| ≤ 2 * M := abs_integral_mul_trig_le hM _ (fun _ => Real.abs_sin_le_one _)
      have hsq1 : cn n ^ 2 ≤ 4 * M ^ 2 := by
        have := sq_le_sq_of_abs_le (by linarith) hcn
        linarith
      have hsq2 : sn n ^ 2 ≤ 4 * M ^ 2 := by
        have := sq_le_sq_of_abs_le (by linarith) hsn
        linarith
      have hpos : 0 ≤ 2 * r ^ (n + 1) := by linarith [r_pow_pos n]
      nlinarith
    have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by simpa [pow_succ'] using hg.mul_left r
    have htop : Summable (fun n : ℕ => 2 * r ^ (n + 1) * (8 * M ^ 2)) := by
      simpa [mul_assoc] using (hg1.mul_left 2).mul_right (8 * M ^ 2)
    exact Summable.of_nonneg_of_le hterm_nonneg hbound htop
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2) :=
    tsum_nonneg hterm_nonneg
  by_contra hle
  push Not at hle
  have ha0_zero : a0 = 0 := by nlinarith
  have htsum_zero : (∑' n : ℕ, 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2)) = 0 := by nlinarith
  have hall_zero : ∀ n : ℕ, cn n = 0 ∧ sn n = 0 := by
    intro n
    have hle_n : 2 * r ^ (n + 1) * (cn n ^ 2 + sn n ^ 2) ≤ 0 := by
      rw [← htsum_zero]
      exact hsummable.le_tsum n (fun k _ => hterm_nonneg k)
    have hpos_r : 0 < 2 * r ^ (n + 1) := by linarith [r_pow_pos n]
    have hsq0 : cn n ^ 2 + sn n ^ 2 = 0 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hfC_cont : Continuous (fun x : ℝ => (f x : ℂ)) := Complex.continuous_ofReal.comp hf
  have hL2 : MemLp (fun x : ℝ => (f x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine MemLp.of_bound hfC_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_real]
    exact hM x ⟨hx.1.le, hx.2⟩
  have hfc_zero : ∀ k : ℤ, fourierCoeffOn hab (fun x : ℝ => (f x : ℂ)) k = 0 := by
    intro k
    rw [fourierCoeffOn_eq_integral]
    have hT : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    have hInt : ∫ x in (-1 : ℝ)..1,
        fourier (-k) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • (f x : ℂ) = 0 := by
      have hexpr : ∀ x : ℝ,
          fourier (-k) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • (f x : ℂ) =
          (((f x * Real.cos ((k : ℝ) * Real.pi * x) : ℝ) : ℂ)) -
          (((f x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ)) * Complex.I := by
        intro x
        rw [smul_eq_mul, fourier_coe_apply]
        have harg : 2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑((1 : ℝ) - (-1 : ℝ)) =
            ↑(-((k : ℝ) * Real.pi * x)) * Complex.I := by
          rw [hT]
          push_cast
          ring
        rw [harg, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast
        ring
      simp_rw [hexpr]
      rw [intervalIntegral.integral_sub (intableC (by fun_prop)) (intableC (by fun_prop)),
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      rcases k with (_ | n) | n
      · simp [ha0_zero, a0]
      · have h := hall_zero n
        simp [cn, sn] at h
        simp [h.1, h.2]
      · have h := hall_zero n
        have h1 : (∫ x in (-1 : ℝ)..1, f x * Real.cos (↑(Int.negSucc n) * Real.pi * x)) = 0 := by
          have harg : ∀ x : ℝ, (↑(Int.negSucc n) : ℝ) * Real.pi * x =
              -(((n + 1 : ℕ) : ℝ) * Real.pi * x) := fun x => by
            rw [Int.cast_negSucc]; push_cast; ring
          simp_rw [harg, Real.cos_neg]
          exact h.1
        have h2 : (∫ x in (-1 : ℝ)..1, f x * Real.sin (↑(Int.negSucc n) * Real.pi * x)) = 0 := by
          have harg : ∀ x : ℝ, (↑(Int.negSucc n) : ℝ) * Real.pi * x =
              -(((n + 1 : ℕ) : ℝ) * Real.pi * x) := fun x => by
            rw [Int.cast_negSucc]; push_cast; ring
          simp_rw [harg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]
          exact neg_eq_zero.mpr h.2
        rw [h1, h2]
        simp
    rw [hInt, smul_zero]
  have hparseval := tsum_sq_fourierCoeffOn hab hL2
  simp_rw [hfc_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero] at hparseval
  have hsq_eq : (∫ x in (-1 : ℝ)..1, ‖(f x : ℂ)‖ ^ 2) = ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsq_eq, smul_eq_mul] at hparseval
  have hzero_sq : (∫ x in (-1 : ℝ)..1, f x ^ 2) = 0 := by linarith
  have hpos_sq := integral_sq_pos hf hne
  linarith

private noncomputable def u0 : ℝ := ∫ y in (-1 : ℝ)..1, Real.cos (ω * y)
private noncomputable def un (n : ℕ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, Real.cos (ω * y) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
private noncomputable def U : ℝ := ∫ y in (-1 : ℝ)..1, Real.cos (ω * y) ^ 2
private noncomputable def V : ℝ := ∫ y in (-1 : ℝ)..1, Real.sin (ω * y) ^ 2

private lemma sin_omega : Real.sin ω = -Real.sqrt 2 / 2 := by
  have h : ω = Real.pi / 4 + Real.pi := by unfold ω; ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_four]
  ring

private lemma sin_two_omega : Real.sin (2 * ω) = 1 := by
  have h : 2 * ω = Real.pi / 2 + 2 * Real.pi := by unfold ω; ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_div_two]

private lemma u0_eq : u0 = -4 * Real.sqrt 2 / (5 * Real.pi) := by
  have hω : ω ≠ 0 := by unfold ω; positivity
  unfold u0
  rw [integral_cos_mul hω, sin_omega]
  unfold ω
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma u0_sq_eq : u0 ^ 2 = 32 / (25 * Real.pi ^ 2) := by
  rw [u0_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma u0_ne_zero : u0 ≠ 0 := by
  intro h
  have := u0_sq_eq
  rw [h] at this
  have hpos : 0 < 32 / (25 * Real.pi ^ 2) := by positivity
  linarith

private lemma U_eq : U = 1 + 2 / (5 * Real.pi) := by
  unfold U
  have htrig : ∀ y : ℝ, Real.cos (ω * y) ^ 2 = (1 + Real.cos (2 * ω * y)) / 2 := by
    intro y
    have := Real.cos_two_mul (ω * y)
    have hmul : 2 * (ω * y) = 2 * ω * y := by ring
    rw [hmul] at this
    linarith
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add intervalIntegrable_const (intable (by fun_prop))]
  have h2ω : 2 * ω ≠ 0 := by unfold ω; positivity
  rw [intervalIntegral.integral_const, integral_cos_mul h2ω, sin_two_omega]
  unfold ω
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [smul_eq_mul]
  field_simp [hpi]
  ring

private lemma V_eq : V = 1 - 2 / (5 * Real.pi) := by
  unfold V
  have htrig : ∀ y : ℝ, Real.sin (ω * y) ^ 2 = (1 - Real.cos (2 * ω * y)) / 2 := by
    intro y
    have := Real.cos_two_mul' (ω * y)
    have h1 := Real.sin_sq_add_cos_sq (ω * y)
    have hmul : 2 * (ω * y) = 2 * ω * y := by ring
    rw [hmul] at this
    linarith
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intable (by fun_prop))]
  have h2ω : 2 * ω ≠ 0 := by unfold ω; positivity
  rw [intervalIntegral.integral_const, integral_cos_mul h2ω, sin_two_omega]
  unfold ω
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [smul_eq_mul]
  field_simp [hpi]
  ring

private lemma un_abs_le (n : ℕ) : |un n| ≤ 2 := by
  have h := abs_integral_mul_trig_le (f := fun y => Real.cos (ω * y)) (M := 1)
    (fun y _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    (fun y => Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y))
    (fun _ => Real.abs_cos_le_one _)
  simpa [un] using h

private lemma un_sq_le (n : ℕ) : un n ^ 2 ≤ 4 := by
  have := sq_le_sq_of_abs_le (by norm_num : (0 : ℝ) ≤ 2) (un_abs_le n)
  linarith

private lemma eigenfunction_even_of_ge_100 {μ : ℝ} {f : ℝ → ℝ}
    (hμ : 100 ≤ μ) (hf : IsEigenfunction K μ f) : IsEvenOn f := by
  rcases hf with ⟨hf_cont, -, hfeq⟩
  set g : ℝ → ℝ := fun x => (f x - f (-x)) / 2
  have hg_cont : Continuous g := by fun_prop
  have hg_odd : ∀ x, g (-x) = -g x := fun x => by dsimp only [g]; ring
  have hK_cont : Continuous K := K_smooth.continuous
  have hg_eig : ∀ x ∈ Set.Icc (-1 : ℝ) 1, integralOp K g x = μ * g x := by
    intro x hx
    have hnegx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := hfeq x hx
    have h2 := hfeq (-x) hnegx
    have hKneg : integralOp K (fun y => f (-y)) x = integralOp K f (-x) := by
      unfold integralOp
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (f := fun y => K (x + y) * f y)
      norm_num at hc
      have hrewrite : (∫ y in (-1 : ℝ)..1, K (x - y) * f (-y)) =
          ∫ y in (-1 : ℝ)..1, K (x + -y) * f (-y) := by
        refine intervalIntegral.integral_congr fun y _ => by ring_nf
      rw [hrewrite, hc]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hev : K (x + y) = K (-x - y) := by
        rw [← K_even (x + y)]
        congr 1; ring
      rw [hev]
    have hlin : integralOp K g x = (integralOp K f x - integralOp K (fun y => f (-y)) x) / 2 := by
      unfold integralOp
      have hfg : ∀ y, K (x - y) * g y = (K (x - y) * f y - K (x - y) * f (-y)) / 2 :=
        fun y => by dsimp only [g]; ring
      simp_rw [hfg, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_sub (intable (by fun_prop)) (intable (by fun_prop))]
    rw [hlin, hKneg, h1, h2]
    dsimp only [g]
    ring
  have hinner_lhs : (∫ x in (-1 : ℝ)..1, g x * integralOp K g x) = μ * ∫ x in (-1 : ℝ)..1, g x ^ 2 := by
    have hcongr : (∫ x in (-1 : ℝ)..1, g x * integralOp K g x) =
        ∫ x in (-1 : ℝ)..1, μ * g x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [hg_eig x hx]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hinner_rhs := inner_K_eq g hg_cont
  have hg0 : ∫ y in (-1 : ℝ)..1, g y = 0 := integral_odd_eq_zero fun x _ => hg_odd x
  have hgcw : ∫ y in (-1 : ℝ)..1, g y * Real.cos (ω * y) = 0 :=
    integral_odd_eq_zero fun x _ => by rw [hg_odd x, mul_neg, Real.cos_neg]; ring
  have hgcn : ∀ n : ℕ, ∫ y in (-1 : ℝ)..1, g y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) = 0 :=
    fun n => integral_odd_eq_zero fun x _ => by rw [hg_odd x, mul_neg, Real.cos_neg]; ring
  rw [hinner_lhs, hg0, hgcw] at hinner_rhs
  simp_rw [hgcn] at hinner_rhs
  have hcs : (∫ y in (-1 : ℝ)..1, g y * Real.sin (ω * y)) ^ 2 ≤
      (∫ y in (-1 : ℝ)..1, g y ^ 2) * V :=
    integral_cauchy_schwarz hg_cont (by fun_prop)
  set β : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, g y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have htsum_le : (∑' n : ℕ, 2 * r ^ (n + 1) * (0 ^ 2 + β n ^ 2)) ≤
      2 * r * (∫ y in (-1 : ℝ)..1, g y ^ 2) := by
    have hle_partial : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, 2 * r ^ (n + 1) * (0 ^ 2 + β n ^ 2) ≤
        2 * r * (∫ y in (-1 : ℝ)..1, g y ^ 2) := by
      intro N
      calc ∑ n ∈ Finset.range N, 2 * r ^ (n + 1) * (0 ^ 2 + β n ^ 2)
          ≤ ∑ n ∈ Finset.range N, 2 * r * β n ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hrpow : r ^ (n + 1) ≤ r := by
              rw [pow_succ']
              have : r ^ n ≤ 1 := pow_le_one₀ r_pos.le r_lt_one.le
              nlinarith [r_pos]
            nlinarith [sq_nonneg (β n)]
        _ = 2 * r * ∑ n ∈ Finset.range N, β n ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 2 * r * (∫ y in (-1 : ℝ)..1, g y ^ 2) := by
            have := r_pos
            gcongr
            exact bessel_sin_finset hg_cont N
    have hnonneg : ∀ n, 0 ≤ 2 * r ^ (n + 1) * (0 ^ 2 + β n ^ 2) := fun n => by
      have := r_pow_pos n; positivity
    have hsumm : Summable (fun n : ℕ => 2 * r ^ (n + 1) * (0 ^ 2 + β n ^ 2)) :=
      summable_of_sum_range_le hnonneg hle_partial
    exact hsumm.tsum_le_of_sum_range_le hle_partial
  have hV_lt : V < 9 / 10 := by
    rw [V_eq]
    have hpi4 := Real.pi_lt_four
    have hpi0 := Real.pi_pos
    have : (1 / 10 : ℝ) < 2 / (5 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hsq_nonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, g y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hineq : μ * ∫ y in (-1 : ℝ)..1, g y ^ 2 ≤
      (100 * V + 2 * r) * ∫ y in (-1 : ℝ)..1, g y ^ 2 := by
    nlinarith
  have hcoeff : 100 * V + 2 * r < μ := by
    norm_num [r]
    linarith
  have hsq_zero : (∫ y in (-1 : ℝ)..1, g y ^ 2) = 0 := by nlinarith
  have hg_zero := (integral_sq_eq_zero_iff hg_cont).mp hsq_zero
  intro x hx
  have h0 := hg_zero x hx
  dsimp only [g] at h0
  linarith

private noncomputable def fμ (μ : ℝ) (x : ℝ) : ℝ :=
  (1 / μ) *
    (1001 * 100 * u0 / (μ - 2002) +
     ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
       Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) +
     100 * Real.cos (ω * x))

private noncomputable def Ψ (μ : ℝ) : ℝ :=
  50 * u0 ^ 2 / (μ - 2002) +
  100 * (U - u0 ^ 2 / 2) / μ +
  ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1)))

private lemma r_pow_le_r (n : ℕ) : r ^ (n + 1) ≤ r := by
  rw [pow_succ']
  have : r ^ n ≤ 1 := pow_le_one₀ r_pos.le r_lt_one.le
  nlinarith [r_pos]

private lemma denom_ge_99 {μ : ℝ} (hμ : 100 ≤ μ) (n : ℕ) : 99 ≤ μ - 2 * r ^ (n + 1) := by
  have := r_pow_le_r n
  norm_num [r] at this ⊢
  linarith

private lemma fμ_series_summable :
    Summable (fun n : ℕ => 200 * r ^ (n + 1) * 2 / 99) := by
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
  have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by simpa [pow_succ'] using hg.mul_left r
  have : (fun n : ℕ => 200 * r ^ (n + 1) * 2 / 99) = fun n => (400 / 99) * r ^ (n + 1) := by
    ext n; ring
  rw [this]
  exact hg1.mul_left _

private lemma fμ_term_bound {μ : ℝ} (hμ : 100 ≤ μ) (n : ℕ) (x : ℝ) :
    ‖(200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
       Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)‖ ≤
    200 * r ^ (n + 1) * 2 / 99 := by
  have hrn := r_pow_pos n
  have hden := denom_ge_99 hμ n
  have hden_pos : 0 < μ - 2 * r ^ (n + 1) := by linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 200),
    abs_of_pos hrn, abs_of_pos hden_pos]
  have h1 : 200 * r ^ (n + 1) * |un n| / (μ - 2 * r ^ (n + 1)) ≤ 200 * r ^ (n + 1) * 2 / 99 :=
    div_le_div₀ (by positivity) (by gcongr; exact un_abs_le n) (by norm_num) hden
  have h2 : |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : 0 ≤ 200 * r ^ (n + 1) * 2 / 99 := by positivity
  calc 200 * r ^ (n + 1) * |un n| / (μ - 2 * r ^ (n + 1)) *
        |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|
      ≤ (200 * r ^ (n + 1) * 2 / 99) * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) h3
    _ = 200 * r ^ (n + 1) * 2 / 99 := mul_one _

private lemma fμ_tsum_continuous {μ : ℝ} (hμ : 100 ≤ μ) :
    Continuous (fun x => ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) :=
  continuous_tsum (u := fun n => 200 * r ^ (n + 1) * 2 / 99)
    (fun n => by fun_prop) fμ_series_summable (fun n x => fμ_term_bound hμ n x)

private lemma fμ_continuous {μ : ℝ} (hμ : 100 ≤ μ) : Continuous (fμ μ) := by
  unfold fμ
  have ht := fμ_tsum_continuous hμ
  fun_prop

private lemma fμ_even (μ : ℝ) : IsEvenOn (fμ μ) := by
  intro x _
  unfold fμ
  simp only [mul_neg, Real.cos_neg]

private lemma integral_fμ_cos_omega {μ : ℝ} (hμ : 100 ≤ μ) (hμ2 : μ ≠ 2002) :
    (∫ x in (-1 : ℝ)..1, fμ μ x * Real.cos (ω * x)) = Ψ μ := by
  unfold fμ
  have htsum_cont := fμ_tsum_continuous hμ
  have h1 : ∀ x : ℝ,
      (1 / μ) *
        (1001 * 100 * u0 / (μ - 2002) +
         ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
           Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) +
         100 * Real.cos (ω * x)) * Real.cos (ω * x) =
      ((1 / μ) * (1001 * 100 * u0 / (μ - 2002)) * Real.cos (ω * x) +
       (1 / μ) * 100 * Real.cos (ω * x) ^ 2) +
      (1 / μ) * ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        (Real.cos (ω * x) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
    intro x
    have hmul :
        (∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) * Real.cos (ω * x) =
        ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          (Real.cos (ω * x) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n => by ring
    set T := ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)
    have hstep : (1 / μ) * (1001 * 100 * u0 / (μ - 2002) + T + 100 * Real.cos (ω * x)) *
        Real.cos (ω * x) =
      ((1 / μ) * (1001 * 100 * u0 / (μ - 2002)) * Real.cos (ω * x) +
       (1 / μ) * 100 * Real.cos (ω * x) ^ 2) + (1 / μ) * (T * Real.cos (ω * x)) := by ring
    rw [hstep, hmul]
  simp_rw [h1]
  have htsum2_cont : Continuous (fun x =>
      (1 / μ) * ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        (Real.cos (ω * x) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x))) := by
    have hEq : (fun x => (1 / μ) * ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        (Real.cos (ω * x) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x))) =
      fun x => (1 / μ) * ((∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) * Real.cos (ω * x)) := by
      ext x
      rw [← tsum_mul_right]
      congr 1
      refine tsum_congr fun n => by ring
    rw [hEq]
    fun_prop
  rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable htsum2_cont),
    intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral_tsum_of_bound (u := fun n => 200 * r ^ (n + 1) * 2 / 99)
    (fun n => by fun_prop) fμ_series_summable ?_]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [← tsum_mul_left]
    have hμ0 : μ ≠ 0 := by linarith
    have htsum_eq :
        (∑' n : ℕ, (1 / μ) * (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1)) *
          ∫ y in (-1 : ℝ)..1, Real.cos (ω * y) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y))) =
        ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1))) := by
      refine tsum_congr fun n => ?_
      change (1 / μ) * (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1)) * un n) = _
      have hden : μ - 2 * r ^ (n + 1) ≠ 0 := by linarith [denom_ge_99 hμ n]
      rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_div, mul_comm (μ - 2 * r ^ (n + 1)) μ]
      congr 1; ring
    rw [htsum_eq]
    unfold Ψ
    change (1 / μ) * (1001 * 100 * u0 / (μ - 2002)) * u0 + (1 / μ) * 100 * U + _ = _
    have hsub0 : μ - 2002 ≠ 0 := sub_ne_zero.mpr hμ2
    congr 1
    field_simp [hμ0, hsub0]
    ring
  · intro n x _
    have hb := fμ_term_bound hμ n x
    have hc : |Real.cos (ω * x)| ≤ 1 := Real.abs_cos_le_one _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
          (|Real.cos (ω * x)| * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|)
        ≤ |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
          (1 * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|) := by gcongr
      _ = |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
          |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)| := by ring
      _ ≤ 200 * r ^ (n + 1) * 2 / 99 := hb

private lemma eigenvalue_ge_100_characterization {μ : ℝ} {f : ℝ → ℝ}
    (hμ : 100 ≤ μ) (hf : IsEigenfunction K μ f) :
    μ ≠ 2002 ∧ Ψ μ = 1 ∧ ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = s * fμ μ x := by
  have heven : IsEvenOn f := eigenfunction_even_of_ge_100 hμ hf
  rcases hf with ⟨hf_cont, hf_ne, hfeq⟩
  set s := ∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y)
  set a0 := ∫ y in (-1 : ℝ)..1, f y
  set an : ℕ → ℝ := fun n => ∫ y in (-1 : ℝ)..1, f y * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hsw : ∫ y in (-1 : ℝ)..1, f y * Real.sin (ω * y) = 0 :=
    integral_odd_eq_zero fun x hx => by rw [heven x hx, mul_neg, Real.sin_neg]; ring
  have hsn : ∀ n : ℕ, ∫ y in (-1 : ℝ)..1, f y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y) = 0 :=
    fun n => integral_odd_eq_zero fun x hx => by rw [heven x hx, mul_neg, Real.sin_neg]; ring
  have hK_exp : ∀ x : ℝ, integralOp K f x =
      1001 * a0 + 100 * s * Real.cos (ω * x) +
      ∑' n : ℕ, 2 * r ^ (n + 1) * an n * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
    intro x
    rw [integralOp_K_eq f hf_cont x, hsw]
    simp_rw [hsn]
    have htsum_eq :
        (∑' n : ℕ, 2 * r ^ (n + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) * an n +
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) * 0)) =
        ∑' n : ℕ, 2 * r ^ (n + 1) * an n * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) :=
      tsum_congr fun n => by ring
    rw [htsum_eq]
    ring
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf_cont.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have han_bound : ∀ n, |an n| ≤ 2 * M := fun n =>
    abs_integral_mul_trig_le hM _ (fun _ => Real.abs_cos_le_one _)
  have hsum_u : Summable (fun n : ℕ => 2 * r ^ (n + 1) * (2 * M)) := by
    have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by simpa [pow_succ'] using hg.mul_left r
    simpa [mul_assoc] using (hg1.mul_left 2).mul_right (2 * M)
  have htsum_bound : ∀ n x, ‖2 * r ^ (n + 1) * an n * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)‖ ≤
      2 * r ^ (n + 1) * (2 * M) := by
    intro n x
    have hrn := r_pow_pos n
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * r ^ (n + 1)),
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc 2 * r ^ (n + 1) * |an n| * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|
        ≤ 2 * r ^ (n + 1) * (2 * M) * 1 := by
          gcongr; exact han_bound n; exact Real.abs_cos_le_one _
      _ = 2 * r ^ (n + 1) * (2 * M) := mul_one _
  have htsum_cont : Continuous (fun x =>
      ∑' n : ℕ, 2 * r ^ (n + 1) * an n * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) :=
    continuous_tsum (u := fun n => 2 * r ^ (n + 1) * (2 * M))
      (fun n => by fun_prop) hsum_u htsum_bound
  have ha0_eq : (μ - 2002) * a0 = 100 * s * u0 := by
    have hL : (∫ x in (-1 : ℝ)..1, integralOp K f x) = μ * a0 := by
      have hc : (∫ x in (-1 : ℝ)..1, integralOp K f x) = ∫ x in (-1 : ℝ)..1, μ * f x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact hfeq x hx
      rw [hc, intervalIntegral.integral_const_mul]
    have hR : (∫ x in (-1 : ℝ)..1, integralOp K f x) = 2002 * a0 + 100 * s * u0 := by
      simp_rw [hK_exp]
      rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable htsum_cont),
        intervalIntegral.integral_add intervalIntegrable_const (intable (by fun_prop)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      rw [intervalIntegral_tsum_of_bound (u := fun n => 2 * r ^ (n + 1) * (2 * M))
        (fun n => by fun_prop) hsum_u (fun n x _ => htsum_bound n x)]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_nat_pi, mul_zero, tsum_zero]
      simp only [smul_eq_mul]
      change (1 - (-1)) * (1001 * a0) + 100 * s * u0 + 0 = _
      ring
    linarith
  have han_eq : ∀ k : ℕ, (μ - 2 * r ^ (k + 1)) * an k = 100 * s * un k := by
    intro k
    have hL : (∫ x in (-1 : ℝ)..1, integralOp K f x * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) =
        μ * an k := by
      have hc : (∫ x in (-1 : ℝ)..1, integralOp K f x * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) =
          ∫ x in (-1 : ℝ)..1, μ * (f x * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        rw [hfeq x hx]
        ring
      rw [hc, intervalIntegral.integral_const_mul]
    have hR : (∫ x in (-1 : ℝ)..1, integralOp K f x * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) =
        100 * s * un k + 2 * r ^ (k + 1) * an k := by
      have h1 : ∀ x : ℝ, integralOp K f x * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x) =
          (1001 * a0 * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x) +
           100 * s * (Real.cos (ω * x) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x))) +
          ∑' n : ℕ, 2 * r ^ (n + 1) * an n *
            (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
             Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) := by
        intro x
        rw [hK_exp x, add_mul, add_mul, ← tsum_mul_right]
        congr 1
        · ring
        · refine tsum_congr fun n => by ring
      simp_rw [h1]
      have htsum2_cont : Continuous (fun x => ∑' n : ℕ, 2 * r ^ (n + 1) * an n *
          (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
           Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x))) := by
        have hEq : (fun x => ∑' n : ℕ, 2 * r ^ (n + 1) * an n *
            (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
             Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x))) =
          fun x => (∑' n : ℕ, 2 * r ^ (n + 1) * an n * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x) := by
          ext x
          rw [← tsum_mul_right]
          refine tsum_congr fun n => by ring
        rw [hEq]
        fun_prop
      rw [intervalIntegral.integral_add (intable (by fun_prop)) (intable htsum2_cont),
        intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_pi k, mul_zero, zero_add]
      rw [intervalIntegral_tsum_of_bound (u := fun n => 2 * r ^ (n + 1) * (2 * M))
        (fun n => by fun_prop) hsum_u (fun n x _ => by
          have hrn := r_pow_pos n
          rw [norm_mul, norm_mul, norm_mul, norm_mul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.norm_of_nonneg hrn.le,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          calc 2 * r ^ (n + 1) * |an n| *
                (|Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)| *
                 |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)|)
              ≤ 2 * r ^ (n + 1) * (2 * M) * (1 * 1) := by
                gcongr
                · exact han_bound n
                · exact Real.abs_cos_le_one _
                · exact Real.abs_cos_le_one _
            _ = 2 * r ^ (n + 1) * (2 * M) := by ring)]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_nat_pi, mul_ite, mul_one, mul_zero]
      rw [tsum_ite_eq]
      rfl
    linarith
  have hμ2 : μ ≠ 2002 := by
    intro hEq
    rw [hEq] at ha0_eq
    have hs0 : s = 0 := by
      have : 100 * s * u0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · linarith
      · exact absurd h2 u0_ne_zero
    have han0 : ∀ n, an n = 0 := by
      intro n
      have h := han_eq n
      rw [hs0, mul_zero, zero_mul] at h
      have hden : 0 < μ - 2 * r ^ (n + 1) := by linarith [denom_ge_99 hμ n]
      exact (mul_eq_zero.mp h).resolve_left hden.ne'
    have hf_const : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = a0 / 2 := by
      intro x hx
      have h1 := hfeq x hx
      rw [hK_exp x, hs0] at h1
      simp_rw [han0, mul_zero, zero_mul, tsum_zero] at h1
      rw [hEq] at h1
      linarith
    have ha0_ne : a0 ≠ 0 := by
      intro h0
      obtain ⟨x, hx, hfx⟩ := hf_ne
      rw [hf_const x hx, h0] at hfx
      simp at hfx
    have hs_eq : s = (a0 / 2) * u0 := by
      calc s = ∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y) := rfl
        _ = ∫ y in (-1 : ℝ)..1, (a0 / 2) * Real.cos (ω * y) := by
            refine intervalIntegral.integral_congr fun y hy => ?_
            rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
            rw [hf_const y hy]
        _ = (a0 / 2) * u0 := intervalIntegral.integral_const_mul _ _
    rw [hs0] at hs_eq
    have : a0 / 2 = 0 := (mul_eq_zero.mp hs_eq.symm).resolve_right u0_ne_zero
    exact ha0_ne (by linarith)
  have ha0_sol : a0 = 100 * s * u0 / (μ - 2002) := by
    have hsub : μ - 2002 ≠ 0 := sub_ne_zero.mpr hμ2
    exact eq_div_of_mul_eq hsub (by linarith)
  have han_sol : ∀ n : ℕ, an n = 100 * s * un n / (μ - 2 * r ^ (n + 1)) := by
    intro n
    have hden : μ - 2 * r ^ (n + 1) ≠ 0 := by linarith [denom_ge_99 hμ n]
    exact eq_div_of_mul_eq hden (by linarith [han_eq n])
  have hf_eq_sfμ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = s * fμ μ x := by
    intro x hx
    have h1 := hfeq x hx
    rw [hK_exp x, ha0_sol] at h1
    simp_rw [han_sol] at h1
    have hμ0 : μ ≠ 0 := by linarith
    have htsum_pull :
        (∑' n : ℕ, 2 * r ^ (n + 1) * (100 * s * un n / (μ - 2 * r ^ (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) =
        s * ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => by ring
    rw [htsum_pull] at h1
    unfold fμ
    set T := ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)
    have hmul : μ * f x = μ * (s * ((1 / μ) * (1001 * 100 * u0 / (μ - 2002) + T + 100 * Real.cos (ω * x)))) := by
      rw [← h1]
      field_simp [hμ0]
      ring
    exact mul_left_cancel₀ hμ0 hmul
  have hs_ne : s ≠ 0 := by
    intro hs0
    obtain ⟨x, hx, hfx⟩ := hf_ne
    rw [hf_eq_sfμ x hx, hs0, zero_mul] at hfx
    exact hfx rfl
  have hΨ_eq : Ψ μ = 1 := by
    have h1 : s = s * Ψ μ := by
      calc s = ∫ y in (-1 : ℝ)..1, f y * Real.cos (ω * y) := rfl
        _ = ∫ y in (-1 : ℝ)..1, s * (fμ μ y * Real.cos (ω * y)) := by
            refine intervalIntegral.integral_congr fun y hy => ?_
            rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
            rw [hf_eq_sfμ y hy]
            ring
        _ = s * Ψ μ := by rw [intervalIntegral.integral_const_mul, integral_fμ_cos_omega hμ hμ2]
    have : s * (Ψ μ - 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hs_ne
    linarith
  exact ⟨hμ2, hΨ_eq, s, hs_ne, hf_eq_sfμ⟩

private lemma isEigenfunction_fμ {μ : ℝ} (hμ : 100 ≤ μ) (hμ2 : μ ≠ 2002) (hΨ : Ψ μ = 1) :
    IsEigenfunction K μ (fμ μ) := by
  have hcont := fμ_continuous hμ
  have heven := fμ_even μ
  have hcos_int : (∫ y in (-1 : ℝ)..1, fμ μ y * Real.cos (ω * y)) = 1 := by
    rw [integral_fμ_cos_omega hμ hμ2, hΨ]
  have hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, fμ μ x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (∫ y in (-1 : ℝ)..1, fμ μ y * Real.cos (ω * y)) =
        ∫ _y in (-1 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      simp [h y hy]
    rw [hcos_int] at h0
    norm_num at h0
  refine ⟨hcont, hne, ?_⟩
  have htsum_cont := fμ_tsum_continuous hμ
  have ha0 : (∫ y in (-1 : ℝ)..1, fμ μ y) = 100 * u0 / (μ - 2002) := by
    unfold fμ
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_add intervalIntegrable_const (intable htsum_cont),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_tsum_of_bound (u := fun n => 200 * r ^ (n + 1) * 2 / 99)
      (fun n => by fun_prop) fμ_series_summable (fun n x _ => fμ_term_bound hμ n x)]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_nat_pi, mul_zero, tsum_zero]
    simp only [smul_eq_mul]
    change (1 / μ) * ((1 - (-1)) * (1001 * 100 * u0 / (μ - 2002)) + 0 + 100 * u0) = _
    have hμ0 : μ ≠ 0 := by linarith
    have hsub0 : μ - 2002 ≠ 0 := sub_ne_zero.mpr hμ2
    field_simp [hμ0, hsub0]
    ring
  have han : ∀ k : ℕ, (∫ y in (-1 : ℝ)..1, fμ μ y * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y)) =
      100 * un k / (μ - 2 * r ^ (k + 1)) := by
    intro k
    unfold fμ
    have h1 : ∀ y : ℝ,
        (1 / μ) * (1001 * 100 * u0 / (μ - 2002) +
          ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
            Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) +
          100 * Real.cos (ω * y)) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) =
        (1 / μ) *
          ((1001 * 100 * u0 / (μ - 2002) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) +
            ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
              (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) *
               Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y))) +
           100 * (Real.cos (ω * y) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y))) := by
      intro y
      have hmul :
          (∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
            Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) =
          ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
            (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) *
             Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y)) := by
        rw [← tsum_mul_right]
        refine tsum_congr fun n => by ring
      set T := ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
      have hstep :
          (1 / μ) * (1001 * 100 * u0 / (μ - 2002) + T + 100 * Real.cos (ω * y)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) =
          (1 / μ) * ((1001 * 100 * u0 / (μ - 2002) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) +
            T * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y)) +
            100 * (Real.cos (ω * y) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y))) := by ring
      rw [hstep, hmul]
    simp_rw [h1]
    have htsum2_cont : Continuous (fun y => ∑' n : ℕ,
        (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) *
           Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y))) := by
      have hEq : (fun y => ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) *
           Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y))) =
        fun y => (∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) := by
        ext y
        rw [← tsum_mul_right]
        refine tsum_congr fun n => by ring
      rw [hEq]
      fun_prop
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intable (by fun_prop)) (intable (by fun_prop)),
      intervalIntegral.integral_add (intable (by fun_prop)) (intable htsum2_cont),
      intervalIntegral.integral_const_mul, integral_cos_nat_pi k, mul_zero, zero_add,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral_tsum_of_bound (u := fun n => 200 * r ^ (n + 1) * 2 / 99)
      (fun n => by fun_prop) fμ_series_summable (fun n y _ => by
        have hb := fμ_term_bound hμ n y
        have hc : |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hb
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
              (|Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)| *
               |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y)|)
            ≤ |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
              (|Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)| * 1) := by gcongr
          _ = |200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))| *
              |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)| := by ring
          _ ≤ 200 * r ^ (n + 1) * 2 / 99 := hb)]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_nat_pi, mul_ite, mul_one, mul_zero]
    rw [tsum_ite_eq]
    change (1 / μ) * (200 * r ^ (k + 1) * un k / (μ - 2 * r ^ (k + 1)) + 100 * un k) = _
    have hμ0 : μ ≠ 0 := by linarith
    have hden0 : μ - 2 * r ^ (k + 1) ≠ 0 := by linarith [denom_ge_99 hμ k]
    have h1' : 200 * r ^ (k + 1) * un k / (μ - 2 * r ^ (k + 1)) + 100 * un k =
        μ * (100 * un k) / (μ - 2 * r ^ (k + 1)) := by
      rw [div_add' _ _ _ hden0]
      congr 1; ring
    rw [h1', one_div, inv_mul_eq_div, div_div, mul_comm (μ - 2 * r ^ (k + 1)) μ, ← div_div,
      mul_div_cancel_left₀ _ hμ0]
  have hsw : (∫ y in (-1 : ℝ)..1, fμ μ y * Real.sin (ω * y)) = 0 :=
    integral_odd_eq_zero fun y hy => by rw [heven y hy, mul_neg, Real.sin_neg]; ring
  have hsn : ∀ n : ℕ, (∫ y in (-1 : ℝ)..1, fμ μ y * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) = 0 :=
    fun n => integral_odd_eq_zero fun y hy => by rw [heven y hy, mul_neg, Real.sin_neg]; ring
  intro x _
  rw [integralOp_K_eq (fμ μ) hcont x, ha0, hcos_int, hsw]
  simp_rw [han, hsn]
  unfold fμ
  have hμ0 : μ ≠ 0 := by linarith
  have htsum_eq :
      (∑' n : ℕ, 2 * r ^ (n + 1) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) * (100 * un n / (μ - 2 * r ^ (n + 1))) +
         Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) * 0)) =
      ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) :=
    tsum_congr fun n => by ring
  rw [htsum_eq]
  set T := ∑' n : ℕ, (200 * r ^ (n + 1) * un n / (μ - 2 * r ^ (n + 1))) *
    Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)
  field_simp [hμ0]
  ring

private lemma isSimpleEigenvalue_of_Ψ_eq_one {μ : ℝ} (hμ : 100 ≤ μ) (hμ2 : μ ≠ 2002) (hΨ : Ψ μ = 1) :
    IsSimpleEigenvalue K μ := by
  refine ⟨⟨fμ μ, isEigenfunction_fμ hμ hμ2 hΨ⟩, ?_⟩
  intro f g hf hg
  obtain ⟨-, -, sf, hsf_ne, hfeq⟩ := eigenvalue_ge_100_characterization hμ hf
  obtain ⟨-, -, sg, -, hgeq⟩ := eigenvalue_ge_100_characterization hμ hg
  refine ⟨sg / sf, fun x hx => ?_⟩
  rw [hfeq x hx, hgeq x hx]
  field_simp [hsf_ne]

private lemma Ψ_series_summable : Summable (fun n : ℕ => 200 * r ^ (n + 1) * 4 / (100 * 99)) := by
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r_pos.le r_lt_one
  have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by simpa [pow_succ'] using hg.mul_left r
  have : (fun n : ℕ => 200 * r ^ (n + 1) * 4 / (100 * 99)) = fun n => (8 / 99) * r ^ (n + 1) := by
    ext n; ring
  rw [this]
  exact hg1.mul_left _

private lemma Ψ_term_le {μ : ℝ} (hμ : 100 ≤ μ) (n : ℕ) :
    200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1))) ≤
      200 * r ^ (n + 1) * 4 / (100 * 99) := by
  have hrn := r_pow_pos n
  have hden := denom_ge_99 hμ n
  have hun_sq := un_sq_le n
  exact div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by nlinarith)

private lemma Ψ_term_summable {μ : ℝ} (hμ : 100 ≤ μ) :
    Summable (fun n : ℕ => 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1)))) :=
  Summable.of_nonneg_of_le
    (fun n => by have := r_pow_pos n; have := denom_ge_99 hμ n; positivity)
    (fun n => Ψ_term_le hμ n) Ψ_series_summable

private lemma Ψ_continuousOn {a b : ℝ} (ha : 100 ≤ a) (h2002 : (2002 : ℝ) ∉ Set.Icc a b) :
    ContinuousOn Ψ (Set.Icc a b) := by
  unfold Ψ
  have h1 : ContinuousOn (fun μ : ℝ => 50 * u0 ^ 2 / (μ - 2002)) (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
    intro μ hμ h0
    exact h2002 (by rwa [sub_eq_zero.mp h0] at hμ)
  have h2 : ContinuousOn (fun μ : ℝ => 100 * (U - u0 ^ 2 / 2) / μ) (Set.Icc a b) := by
    refine continuousOn_const.div continuousOn_id ?_
    intro μ hμ
    linarith [hμ.1]
  have h3 : ContinuousOn (fun μ : ℝ =>
      ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1)))) (Set.Icc a b) := by
    refine continuousOn_tsum (u := fun n => 200 * r ^ (n + 1) * 4 / (100 * 99)) ?_
      Ψ_series_summable ?_
    · intro n
      refine continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)) ?_
      intro μ hμ
      have hμ100 : 100 ≤ μ := ha.trans hμ.1
      have hden := denom_ge_99 hμ100 n
      exact mul_ne_zero (by linarith) (by linarith)
    · intro n μ hμ
      have hμ100 : 100 ≤ μ := ha.trans hμ.1
      have hrn := r_pow_pos n
      have hden := denom_ge_99 hμ100 n
      rw [Real.norm_of_nonneg (by positivity)]
      exact Ψ_term_le hμ100 n
  exact (h1.add h2).add h3

private lemma U_sub_half_u0_sq_gt_one : 1.02 < U - u0 ^ 2 / 2 := by
  rw [U_eq, u0_sq_eq]
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h1 : (1 / 10 : ℝ) < 2 / (5 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h2 : 32 / (25 * Real.pi ^ 2) / 2 < 8 / 100 := by
    have : 16 / (25 * Real.pi ^ 2) < 16 / (25 * 9) := by
      gcongr
      nlinarith
    have hEq : 32 / (25 * Real.pi ^ 2) / 2 = 16 / (25 * Real.pi ^ 2) := by ring
    rw [hEq]
    linarith
  linarith

private lemma Ψ_tsum_anti {μ₁ μ₂ : ℝ} (h1 : 100 ≤ μ₁) (hlt : μ₁ < μ₂) :
    (∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ₂ * (μ₂ - 2 * r ^ (n + 1)))) ≤
    ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ₁ * (μ₁ - 2 * r ^ (n + 1))) := by
  have h2 : 100 ≤ μ₂ := by linarith
  refine Summable.tsum_le_tsum (fun n => ?_) (Ψ_term_summable h2) (Ψ_term_summable h1)
  have hrn := r_pow_pos n
  have hden1 := denom_ge_99 h1 n
  have hden2 := denom_ge_99 h2 n
  exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)

private lemma Ψ_strictAnti_left {μ₁ μ₂ : ℝ} (h1 : 100 ≤ μ₁) (hlt : μ₁ < μ₂) (h2 : μ₂ < 2002) :
    Ψ μ₂ < Ψ μ₁ := by
  unfold Ψ
  have hterm1 : 50 * u0 ^ 2 / (μ₂ - 2002) < 50 * u0 ^ 2 / (μ₁ - 2002) := by
    have hpos : 0 < 50 * u0 ^ 2 := by positivity [u0_ne_zero]
    have hneg1 : μ₁ - 2002 < 0 := by linarith
    have hneg2 : μ₂ - 2002 < 0 := by linarith
    have hdiff : 50 * u0 ^ 2 / (μ₁ - 2002) - 50 * u0 ^ 2 / (μ₂ - 2002) =
        50 * u0 ^ 2 * (μ₂ - μ₁) / ((μ₁ - 2002) * (μ₂ - 2002)) := by
      field_simp [hneg1.ne, hneg2.ne]
      ring
    have hquot : 0 < 50 * u0 ^ 2 * (μ₂ - μ₁) / ((μ₁ - 2002) * (μ₂ - 2002)) :=
      div_pos (by nlinarith) (by nlinarith)
    linarith
  have hterm2 : 100 * (U - u0 ^ 2 / 2) / μ₂ < 100 * (U - u0 ^ 2 / 2) / μ₁ :=
    div_lt_div_of_pos_left (by linarith [U_sub_half_u0_sq_gt_one]) (by linarith) hlt
  have hterm3 := Ψ_tsum_anti h1 hlt
  linarith

private lemma Ψ_strictAnti_right {μ₁ μ₂ : ℝ} (h1 : 2002 < μ₁) (hlt : μ₁ < μ₂) :
    Ψ μ₂ < Ψ μ₁ := by
  unfold Ψ
  have hterm1 : 50 * u0 ^ 2 / (μ₂ - 2002) < 50 * u0 ^ 2 / (μ₁ - 2002) :=
    div_lt_div_of_pos_left (by positivity [u0_ne_zero]) (by linarith) (by linarith)
  have hterm2 : 100 * (U - u0 ^ 2 / 2) / μ₂ < 100 * (U - u0 ^ 2 / 2) / μ₁ :=
    div_lt_div_of_pos_left (by linarith [U_sub_half_u0_sq_gt_one]) (by linarith) hlt
  have hterm3 := Ψ_tsum_anti (by linarith) hlt
  linarith

private lemma Ψ_tsum_le_1 {μ : ℝ} (hμ : 100 ≤ μ) :
    (∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1)))) ≤ 1 / 100 := by
  have h1 : (∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (μ * (μ - 2 * r ^ (n + 1)))) ≤
      ∑' n : ℕ, 200 * r ^ (n + 1) * 4 / (100 * 99) :=
    Summable.tsum_le_tsum (fun n => Ψ_term_le hμ n) (Ψ_term_summable hμ) Ψ_series_summable
  have h2 : (∑' n : ℕ, 200 * r ^ (n + 1) * 4 / (100 * 99)) = (8 / 99) * (r / (1 - r)) := by
    have hEq : (fun n : ℕ => 200 * r ^ (n + 1) * 4 / (100 * 99)) =
        fun n => (8 / 99) * (r * r ^ n) := by ext n; rw [pow_succ']; ring
    rw [hEq, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one r_pos.le r_lt_one]
    ring
  rw [h2] at h1
  norm_num [r] at h1 ⊢
  linarith

private lemma Ψ_100_gt_one : 1 < Ψ 100 := by
  unfold Ψ
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (100 * (100 - 2 * r ^ (n + 1))) :=
    tsum_nonneg fun n => by
      have := r_pow_pos n
      have := denom_ge_99 (le_refl 100) n
      positivity
  have hu0_sq_lt : u0 ^ 2 < 2 / 10 := by
    rw [u0_sq_eq]
    have hpi3 := Real.pi_gt_three
    have : 32 / (25 * Real.pi ^ 2) < 32 / (25 * 9) := by gcongr; nlinarith
    linarith
  have hterm1 : -1 / 100 < 50 * u0 ^ 2 / (100 - 2002) := by
    have hsub : (100 : ℝ) - 2002 = -1902 := by norm_num
    rw [hsub]
    linarith
  have hterm2 : 1.02 < 100 * (U - u0 ^ 2 / 2) / 100 := by
    have := U_sub_half_u0_sq_gt_one
    linarith
  linarith

private lemma Ψ_2001_lt_one : Ψ 2001 < 1 := by
  unfold Ψ
  have hu0_sq_gt : 8 / 100 < u0 ^ 2 := by
    rw [u0_sq_eq]
    have hpi4 := Real.pi_lt_four
    have : 32 / (25 * 16) = (8 / 100 : ℝ) := by norm_num
    rw [← this]
    gcongr
    nlinarith [Real.pi_pos]
  have hterm1 : 50 * u0 ^ 2 / (2001 - 2002) < -4 := by
    have hsub : (2001 : ℝ) - 2002 = -1 := by norm_num
    rw [hsub]
    linarith
  have hU_lt : U < 2 := by
    rw [U_eq]
    have hpi3 := Real.pi_gt_three
    have : 2 / (5 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hterm2 : 100 * (U - u0 ^ 2 / 2) / 2001 < 1 := by
    have : U - u0 ^ 2 / 2 < 2 := by nlinarith [sq_nonneg u0]
    linarith
  have hterm3 := Ψ_tsum_le_1 (by norm_num : (100 : ℝ) ≤ 2001)
  linarith

private lemma Ψ_2003_gt_one : 1 < Ψ 2003 := by
  unfold Ψ
  have hu0_sq_gt : 8 / 100 < u0 ^ 2 := by
    rw [u0_sq_eq]
    have hpi4 := Real.pi_lt_four
    have : 32 / (25 * 16) = (8 / 100 : ℝ) := by norm_num
    rw [← this]
    gcongr
    nlinarith [Real.pi_pos]
  have hterm1 : 4 < 50 * u0 ^ 2 / (2003 - 2002) := by
    have hsub : (2003 : ℝ) - 2002 = 1 := by norm_num
    rw [hsub]
    linarith
  have hterm2 : 0 < 100 * (U - u0 ^ 2 / 2) / 2003 := by
    have := U_sub_half_u0_sq_gt_one
    linarith
  have hterm3 : 0 ≤ ∑' n : ℕ, 200 * r ^ (n + 1) * un n ^ 2 / (2003 * (2003 - 2 * r ^ (n + 1))) :=
    tsum_nonneg fun n => by
      have := r_pow_pos n
      have := denom_ge_99 (by norm_num : (100 : ℝ) ≤ 2003) n
      positivity
  linarith

private lemma Ψ_10000_lt_one : Ψ 10000 < 1 := by
  unfold Ψ
  have hu0_sq_lt : u0 ^ 2 < 2 / 10 := by
    rw [u0_sq_eq]
    have hpi3 := Real.pi_gt_three
    have : 32 / (25 * Real.pi ^ 2) < 32 / (25 * 9) := by gcongr; nlinarith
    linarith
  have hU_lt : U < 2 := by
    rw [U_eq]
    have hpi3 := Real.pi_gt_three
    have : 2 / (5 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hterm1 : 50 * u0 ^ 2 / (10000 - 2002) < 1 / 100 := by
    have hsub : (10000 : ℝ) - 2002 = 7998 := by norm_num
    rw [hsub]
    linarith
  have hterm2 : 100 * (U - u0 ^ 2 / 2) / 10000 < 1 / 10 := by
    have : U - u0 ^ 2 / 2 < 2 := by nlinarith [sq_nonneg u0]
    linarith
  have hterm3 := Ψ_tsum_le_1 (by norm_num : (100 : ℝ) ≤ 10000)
  linarith

end MO146505Disproof

open MO146505Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146505.main) := by
  intro hmain
  have hcont_left : ContinuousOn Ψ (Set.Icc 100 2001) :=
    Ψ_continuousOn le_rfl (fun h => by linarith [h.2])
  obtain ⟨μ₂, hμ₂_mem, hΨ₂⟩ := intermediate_value_Icc' (by norm_num : (100 : ℝ) ≤ 2001) hcont_left
    ⟨Ψ_2001_lt_one.le, Ψ_100_gt_one.le⟩
  have hcont_right : ContinuousOn Ψ (Set.Icc 2003 10000) :=
    Ψ_continuousOn (by norm_num) (fun h => by linarith [h.1])
  obtain ⟨μ₁, hμ₁_mem, hΨ₁⟩ := intermediate_value_Icc' (by norm_num : (2003 : ℝ) ≤ 10000) hcont_right
    ⟨Ψ_10000_lt_one.le, Ψ_2003_gt_one.le⟩
  have hμ₂_ge : 100 ≤ μ₂ := hμ₂_mem.1
  have hμ₂_lt : μ₂ < 2002 := by linarith [hμ₂_mem.2]
  have hμ₁_gt : 2002 < μ₁ := by linarith [hμ₁_mem.1]
  have hμ₁_ge : 100 ≤ μ₁ := by linarith
  have hsimple₁ : IsSimpleEigenvalue K μ₁ :=
    isSimpleEigenvalue_of_Ψ_eq_one hμ₁_ge hμ₁_gt.ne' hΨ₁
  have hsimple₂ : IsSimpleEigenvalue K μ₂ :=
    isSimpleEigenvalue_of_Ψ_eq_one hμ₂_ge hμ₂_lt.ne hΨ₂
  have hno_between : ∀ μ : ℝ, μ₂ < μ → μ < μ₁ → ¬ IsEigenvalue K μ := by
    intro μ hlt1 hlt2 ⟨f, hf⟩
    have hμ100 : 100 ≤ μ := by linarith
    obtain ⟨hμ2002, hΨμ, -⟩ := eigenvalue_ge_100_characterization hμ100 hf
    rcases lt_or_gt_of_ne hμ2002 with hlt | hgt
    · have := Ψ_strictAnti_left hμ₂_ge hlt1 hlt
      linarith
    · have := Ψ_strictAnti_right hgt hlt2
      linarith
  have heig₁ : IsEigenfunction K μ₁ (fμ μ₁) := isEigenfunction_fμ hμ₁_ge hμ₁_gt.ne' hΨ₁
  have heig₂ : IsEigenfunction K μ₂ (fμ μ₂) := isEigenfunction_fμ hμ₂_ge hμ₂_lt.ne hΨ₂
  have hiff := hmain K K_smooth K_even K_pos K_spd μ₁ μ₂ (by linarith) (by linarith)
    hsimple₁ hsimple₂ hno_between (fμ μ₁) (fμ μ₂) heig₁ heig₂
  have hodd₂ : IsOddOn (fμ μ₂) := hiff.mp (fμ_even μ₁)
  have heven₂ : IsEvenOn (fμ μ₂) := fμ_even μ₂
  obtain ⟨x, hx, hfx⟩ := heig₂.2.1
  have h1 := heven₂ x hx
  have h2 := hodd₂ x hx
  exact hfx (by linarith)
