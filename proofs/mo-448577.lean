import OMAStatements.S_mo_448577
import Mathlib

open Real Set MeasureTheory Filter
open scoped Interval Topology

namespace TwoConcentrationPoints

noncomputable section

private def test (t : ℝ) : ℝ := (1 + sin t) / 2

private theorem test_smooth : ContDiff ℝ ⊤ test := by
  unfold test
  fun_prop

private theorem test_mem (t : ℝ) : test t ∈ Icc (0 : ℝ) 1 := by
  unfold test
  exact ⟨by linarith [neg_one_le_sin t], by linarith [sin_le_one t]⟩

private theorem test_symm (t : ℝ) : test t + test (2 * π - t) = 1 := by
  unfold test
  rw [sin_two_pi_sub]
  ring

private theorem test_deriv (t : ℝ) : deriv test t = cos t / 2 := by
  exact ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_sin t)).div_const 2 |>.deriv.trans (by ring)

private def rho (a t : ℝ) : ℝ := exp (a * (2 * sin t ^ 2 - 1))

private theorem rho_cont (a : ℝ) : Continuous (rho a) := by unfold rho; fun_prop

private theorem rho_pos (a t : ℝ) : 0 < rho a t := exp_pos _

private theorem rho_symm (a t : ℝ) : rho a (2 * π - t) = rho a t := by
  unfold rho
  rw [sin_two_pi_sub, neg_sq]

private theorem second_moment_bounds (a : ℝ) :
    let Z := ∫ t in (0 : ℝ)..(2 * π), rho a t
    let M := ∫ t in (0 : ℝ)..(2 * π), rho a t * test t ^ 2
    Z / 4 ≤ M ∧ M ≤ Z / 2 := by
  dsimp only
  let g := fun t : ℝ => rho a t * test t ^ 2
  have gc : Continuous g := (rho_cont a).mul (test_smooth.continuous.pow 2)
  have sym : (∫ t in (0 : ℝ)..(2 * π), g (2 * π - t)) = ∫ t in (0 : ℝ)..(2 * π), g t := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have ag : Continuous (fun t => g (2 * π - t)) := gc.comp (continuous_const.sub continuous_id)
  have paired := intervalIntegral.integral_add (gc.intervalIntegrable (μ := volume) 0 (2 * π))
    (ag.intervalIntegrable (μ := volume) 0 (2 * π))
  rw [sym] at paired
  have lower (t : ℝ) (_ : t ∈ Icc 0 (2 * π)) :
      (1 / 2) * rho a t ≤ g t + g (2 * π - t) := by
    have h := test_symm t
    have hs : 1 / 2 ≤ test t ^ 2 + test (2 * π - t) ^ 2 := by
      rw [show test (2 * π - t) = 1 - test t by linarith]
      nlinarith [sq_nonneg (test t - 1 / 2)]
    dsimp [g]
    rw [rho_symm, ← mul_add, mul_comm (1 / 2)]
    exact mul_le_mul_of_nonneg_left hs (rho_pos a t).le
  have upper (t : ℝ) (_ : t ∈ Icc 0 (2 * π)) :
      g t + g (2 * π - t) ≤ rho a t := by
    have h := test_symm t
    have b (x : ℝ) : test x ^ 2 ≤ test x := by
      nlinarith [mul_nonneg (test_mem x).1 (sub_nonneg.mpr (test_mem x).2)]
    dsimp [g]
    rw [rho_symm, ← mul_add]
    have hs : test t ^ 2 + test (2 * π - t) ^ 2 ≤ 1 := by
      linarith [b t, b (2 * π - t)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (rho_pos a t).le
  have hab : (0 : ℝ) ≤ 2 * π := by positivity
  have hl := intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (rho_cont a)).intervalIntegrable (μ := volume) _ _)
    ((gc.add ag).intervalIntegrable (μ := volume) _ _) lower
  have hu := intervalIntegral.integral_mono_on hab ((gc.add ag).intervalIntegrable (μ := volume) _ _)
    ((rho_cont a).intervalIntegrable (μ := volume) _ _) upper
  simp only [Pi.mul_apply, Pi.add_apply] at hl hu
  rw [intervalIntegral.integral_const_mul, paired] at hl
  rw [paired] at hu
  dsimp [g] at hl hu
  exact ⟨by linarith, by linarith⟩

private theorem small_cosine_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < (∫ t in (0 : ℝ)..(2 * π), rho a t) ∧
      (∫ t in (0 : ℝ)..(2 * π), rho a t * cos t ^ 2) ≤ ε * (∫ t in (0 : ℝ)..(2 * π), rho a t) := by
  let η := ε / 2
  have η0 : 0 < η := by dsimp [η]; positivity
  have pit := pi_pos
  have ct : Continuous (fun t : ℝ => cos t ^ 2) := continuous_cos.pow _
  have ev : ∀ᶠ t in 𝓝 (π / 2), cos t ^ 2 < η / 2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨r, hr, mem⟩ := Metric.eventually_nhds_iff.mp ev
  let δ := min (r / 2) (π / 4)
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have δr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have δπ : δ ≤ π / 4 := min_le_right _ _
  let a := ((2 * π) / (δ * η) + 1) / η
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  let Z := ∫ t in (0 : ℝ)..(2 * π), rho a t
  have lo : δ * exp (a * (1 - η)) ≤ Z := by
    have hab : π / 2 - δ ≤ π / 2 := by linarith
    have pt (t : ℝ) (ht : t ∈ Icc (π / 2 - δ) (π / 2)) : exp (a * (1 - η)) ≤ rho a t := by
      have ht' : dist t (π / 2) < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        linarith [ht.1]
      have h := mem ht'
      have eq := sin_sq_add_cos_sq t
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith) a0
    have leSeg := intervalIntegral.integral_mono_on (μ := volume) hab
      (continuous_const.intervalIntegrable (μ := volume) _ _)
      ((rho_cont a).intervalIntegrable (μ := volume) _ _) pt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show π / 2 - (π / 2 - δ) = δ by ring] at leSeg
    exact leSeg.trans (intervalIntegral.integral_mono_interval
      (by linarith) hab (by linarith)
      (Filter.Eventually.of_forall fun x => (rho_pos a x).le)
      ((rho_cont a).intervalIntegrable (μ := volume) _ _))
  have big : (2 * π) * exp (a * (1 - 2 * η)) ≤ η * Z := by
    have aq : (2 * π) / (δ * η) ≤ a * η := by
      dsimp [a]
      rw [div_mul_cancel₀ _ η0.ne']
      linarith
    have aexp : a * η ≤ exp (a * η) := by linarith [add_one_le_exp (a * η)]
    have h := (div_le_iff₀ (mul_pos δ0 η0)).1 (aq.trans aexp)
    calc (2 * π) * exp (a * (1 - 2 * η)) ≤
        (exp (a * η) * (δ * η)) * exp (a * (1 - 2 * η)) :=
          mul_le_mul_of_nonneg_right h (exp_nonneg _)
      _ = η * (δ * exp (a * (1 - η))) := by
        rw [show a * (1 - η) = a * η + a * (1 - 2 * η) by ring, exp_add]
        ring
      _ ≤ η * Z := mul_le_mul_of_nonneg_left lo η0.le
  refine ⟨a, (mul_pos δ0 (exp_pos _)).trans_le lo, ?_⟩
  have pt (t : ℝ) (_ : t ∈ Icc 0 (2 * π)) :
      rho a t * cos t ^ 2 ≤ η * rho a t + exp (a * (1 - 2 * η)) := by
    by_cases h : cos t ^ 2 ≤ η
    · exact (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h (rho_pos a t).le :
        rho a t * cos t ^ 2 ≤ η * rho a t).trans (le_add_of_nonneg_right (exp_nonneg _))
    · have hρ : rho a t ≤ exp (a * (1 - 2 * η)) := by
        apply exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (by linarith [sin_sq_add_cos_sq t]) a0
      have hc : cos t ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
      calc rho a t * cos t ^ 2 ≤ rho a t * 1 := mul_le_mul_of_nonneg_left hc (rho_pos a t).le
        _ ≤ exp (a * (1 - 2 * η)) := by simpa using hρ
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg η0.le (rho_pos a t).le)
  have c₁ : Continuous (fun t : ℝ => η * rho a t) := continuous_const.mul (rho_cont a)
  have c₂ : Continuous (fun _ : ℝ => exp (a * (1 - 2 * η))) := continuous_const
  have h := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 2 * π by positivity)
    (((rho_cont a).mul ct).intervalIntegrable (μ := volume) _ _)
    ((c₁.add c₂).intervalIntegrable (μ := volume) _ _) pt
  simp only [Pi.mul_apply, Pi.add_apply] at h
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable (μ := volume) _ _)
    (c₂.intervalIntegrable (μ := volume) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  change _ ≤ η * Z + (2 * π) * exp (a * (1 - 2 * η)) at h
  change _ ≤ ε * Z
  dsimp [η] at h big
  linarith

open OMA.S_mo_448577

private def parameters (a : ℝ) : Fin 2 → ℝ × ℝ := ![(0, 0), (-a, 0)]

private theorem weight_eq (a t : ℝ) : weight (parameters a) t = rho a t := by
  unfold weight rho
  congr 1
  simp [Fin.sum_univ_two, parameters]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.cos_two_mul_eq_one_sub]
  ring

private theorem not_uniform : ¬ type_of% @OMA.S_mo_448577.main := by
  intro uniform
  obtain ⟨C, hC, bound⟩ := uniform 2 (by decide)
  let L := -(log (1 / 2)) / 4
  have Lpos : 0 < L := by
    have h := log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp [L]
    linarith
  let ε := L / (C + 2)
  have ε0 : 0 < ε := div_pos Lpos (by positivity)
  obtain ⟨a, zpos, sm⟩ := small_cosine_moment ε ε0
  let Z := ∫ t in (0 : ℝ)..(2 * π), rho a t
  let M := ∫ t in (0 : ℝ)..(2 * π), rho a t * test t ^ 2
  let E := ∫ t in (0 : ℝ)..(2 * π), rho a t * (test t ^ 2 * log (test t ^ 2))
  let J := ∫ t in (0 : ℝ)..(2 * π), rho a t * cos t ^ 2
  change 0 < Z at zpos
  change J ≤ ε * Z at sm
  have mom := second_moment_bounds a
  change Z / 4 ≤ M ∧ M ≤ Z / 2 at mom
  have hlo : 1 / 4 ≤ M / Z := (le_div_iff₀ zpos).2 (by linarith [mom.1])
  have hhi : M / Z ≤ 1 / 2 := (div_le_iff₀ zpos).2 (by linarith [mom.2])
  have hlog := log_le_log (by linarith : 0 < M / Z) hhi
  have entTerm : (M / Z) * log (M / Z) ≤ -L := by
    have hn : log (1 / 2 : ℝ) ≤ 0 := (log_neg (by norm_num) (by norm_num)).le
    have h₁ := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ M / Z)
    have h₂ := mul_le_mul_of_nonpos_right hlo hn
    dsimp [L]
    linarith
  have ent_pt (t : ℝ) (_ : t ∈ Icc 0 (2 * π)) :
      (-1 / 2) * (rho a t * cos t ^ 2) ≤ rho a t * (test t ^ 2 * log (test t ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (test_mem t).1)
      (show 0 ≤ 2 * test t by linarith [(test_mem t).1])
    have eq : 2 * test t * (test t - 1) = (-1 / 2) * cos t ^ 2 := by
      unfold test
      nlinarith [sin_sq_add_cos_sq t]
    rw [eq] at h
    have hs : -1 / 2 * cos t ^ 2 ≤ test t ^ 2 * log (test t ^ 2) := by
      rw [Real.log_pow]
      nlinarith only [h]
    nlinarith only [mul_le_mul_of_nonneg_left hs (rho_pos a t).le]
  have c₁ := (continuous_const (y := (-1 / 2 : ℝ))).mul ((rho_cont a).mul (continuous_cos.pow 2))
  have c₂ := (rho_cont a).mul (continuous_mul_log.comp (test_smooth.continuous.pow 2))
  have entropyInt := intervalIntegral.integral_mono_on (μ := volume)
    (show (0 : ℝ) ≤ 2 * π by positivity)
    (c₁.intervalIntegrable (μ := volume) _ _)
    (c₂.intervalIntegrable (μ := volume) _ _) ent_pt
  simp only [Pi.mul_apply] at entropyInt
  rw [intervalIntegral.integral_const_mul] at entropyInt
  change -1 / 2 * J ≤ E at entropyInt
  have der : (∫ t in (0 : ℝ)..(2 * π), rho a t * deriv test t ^ 2) = (1 / 4) * J := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change rho a t * deriv test t ^ 2 = (1 / 4) * (rho a t * cos t ^ 2)
    rw [test_deriv]
    ring
  have bad := bound (parameters a) test test_smooth
  simp only [entropy, mean, weight_eq, der] at bad
  change E / Z - M / Z * log (M / Z) ≤ C * ((1 / 4) * J / Z) at bad
  have hE : -(ε / 2) ≤ E / Z := (le_div_iff₀ zpos).2 (by linarith)
  have hD : (1 / 4) * J / Z ≤ ε / 4 := (div_le_iff₀ zpos).2 (by linarith)
  have hc := mul_le_mul_of_nonneg_left hD hC.le
  have eq : ε * (C + 2) = L := div_mul_cancel₀ _ (by positivity : C + 2 ≠ 0)
  nlinarith

end

end TwoConcentrationPoints

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448577.main) :=
  TwoConcentrationPoints.not_uniform