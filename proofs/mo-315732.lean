import OMAStatements.S_mo_315732
import Mathlib

open Filter MeasureTheory

namespace MO315732Aux

open OMA.S_mo_315732

lemma erf_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp (-1) * x ≤ erf x := by
  unfold erf
  have hint : x * Real.exp (-1) ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by
    have := intervalIntegral.integral_mono_on hx0
      (continuous_const.intervalIntegrable (μ := volume) 0 x)
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(u ^ 2))).intervalIntegrable (μ := volume) 0 x)
      (fun u hu => Real.exp_le_exp.2 (by nlinarith [hu.1, hu.2]) :
        ∀ u ∈ Set.Icc (0 : ℝ) x, Real.exp (-1) ≤ Real.exp (-(u ^ 2)))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hpipos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 1 ≤ 2 / Real.sqrt Real.pi := by rw [le_div_iff₀ hpipos]; linarith
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) :=
    le_trans (mul_nonneg hx0 (Real.exp_pos _).le) hint
  calc Real.exp (-1) * x = x * Real.exp (-1) := by ring
    _ ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := hint
    _ = 1 * ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hI0

lemma key (C : ℝ) (hC : 0 < C) (d : ℕ) (hd : 1000 * (C + 1) ≤ (d : ℝ)) :
    Real.exp (C * 1 ^ 4 * ((1 : ℕ) : ℝ) ^ 2 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2) < moment d d 1 1 := by
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hsq1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hd1
  set x : ℝ := 1 / Real.sqrt d with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hsq]; exact hsq1
  have herf := erf_lower x hx0 hx1
  -- the deviation at the all-true configuration
  set y : ℝ := (d : ℝ) * erf x with hy
  have hdev : deviation d 1 (fun _ : Fin d => true) = Real.exp y - 1 := by
    unfold deviation
    simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hy, hx]
  have hy_low : 0.36 * Real.sqrt d ≤ y := by
    have h1 : (d : ℝ) * (Real.exp (-1) * x) = Real.exp (-1) * Real.sqrt d := by
      have hs2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
      calc (d : ℝ) * (Real.exp (-1) * x)
          = Real.exp (-1) * ((Real.sqrt d * Real.sqrt d) / Real.sqrt d) := by rw [hs2, hx]; ring
        _ = Real.exp (-1) * Real.sqrt d := by rw [mul_self_div_self]
    have h2 : (d : ℝ) * (Real.exp (-1) * x) ≤ y := mul_le_mul_of_nonneg_left herf hdpos.le
    have h3 := Real.exp_neg_one_gt_d9
    nlinarith
  have hy0 : 0 ≤ y := le_trans (by positivity) hy_low
  set D : ℝ := Real.exp y - 1 with hD
  have hD_low : 0.0648 * (d : ℝ) ≤ D := by
    have := Real.quadratic_le_exp_of_nonneg hy0
    have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
    have : 0.36 ^ 2 * Real.sqrt d ^ 2 ≤ y ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hy_low
      nlinarith
    nlinarith
  -- moment lower bound
  have hmom : Real.exp (1 * D * D) / (4 : ℝ) ^ d ≤ moment d d 1 1 := by
    unfold moment
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hpos : ∀ z w : Fin d → Bool, 0 ≤ Real.exp (((1 : ℕ) : ℝ) * deviation d 1 z * deviation d 1 w) :=
      fun _ _ => (Real.exp_pos _).le
    calc Real.exp (1 * D * D)
        = Real.exp (((1 : ℕ) : ℝ) * deviation d 1 (fun _ => true) * deviation d 1 (fun _ => true)) := by
          rw [hdev]; push_cast; rfl
      _ ≤ ∑ w : Fin d → Bool, Real.exp (((1 : ℕ) : ℝ) * deviation d 1 (fun _ => true) * deviation d 1 w) :=
          Finset.single_le_sum (fun w _ => hpos _ w) (Finset.mem_univ _)
      _ ≤ ∑ z : Fin d → Bool, ∑ w : Fin d → Bool,
            Real.exp (((1 : ℕ) : ℝ) * deviation d 1 z * deviation d 1 w) :=
          Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun w _ => hpos z w) (Finset.mem_univ _)
  -- 4^d ≤ exp(3 d)
  have h4 : (4 : ℝ) ^ d ≤ Real.exp (3 * d) := by
    have hl : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    calc (4 : ℝ) ^ d = Real.exp (d * Real.log 4) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (3 * d) := Real.exp_le_exp.2 (by nlinarith)
  have hrhs : C * 1 ^ 4 * ((1 : ℕ) : ℝ) ^ 2 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = C := by
    push_cast
    field_simp
  rw [hrhs]
  have hbig : C + 3 * d < 1 * D * D := by nlinarith
  calc Real.exp C < Real.exp (1 * D * D - 3 * d) := Real.exp_lt_exp.2 (by linarith)
    _ = Real.exp (1 * D * D) / Real.exp (3 * d) := Real.exp_sub _ _
    _ ≤ Real.exp (1 * D * D) / (4 : ℝ) ^ d :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h4
    _ ≤ moment d d 1 1 := hmom

end MO315732Aux

open MO315732Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315732.main) := by
  rintro ⟨C, hC, h⟩
  have htend : Tendsto (fun d : ℕ => ((fun d : ℕ => d) d : ℝ) / Real.sqrt ((d : ℕ) : ℝ)) atTop atTop := by
    have := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine this.congr fun d => ?_
    simp only [Function.comp_apply]
    exact Real.div_sqrt.symm
  have hev := h 1 1 one_pos le_rfl le_rfl (fun d => d) (fun d hd => ⟨hd, le_rfl⟩) htend
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨M, hM⟩ := exists_nat_ge (1000 * (C + 1))
  have hle := hN (max N M) (le_max_left _ _)
  have hlt := key C hC (max N M) (le_trans hM (by exact_mod_cast le_max_right N M))
  simp only [Nat.cast_one] at hle hlt
  linarith
