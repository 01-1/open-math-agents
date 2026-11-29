import OMAStatements.S_oeis_a080795
import Mathlib

namespace OMA.P_oeis_a080795

open PowerSeries OMA.S_oeis_a080795

private lemma sqrtTwo_sq : sqrtTwo ^ 2 = 2 := by
  unfold sqrtTwo
  exact Real.sq_sqrt (by norm_num)

private lemma coeff_exp (n : ℕ) :
    PowerSeries.coeff n exponential = ((n.factorial : ℝ))⁻¹ := by
  unfold exponential
  rw [PowerSeries.coeff_exp]
  simp

private lemma my_constantCoeff_rescale (a : ℝ) (f : PowerSeries ℝ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma my_rescale_C (a r : ℝ) : PowerSeries.rescale a (C r) = C r := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  cases n <;> simp

private lemma coeff_rescale_exp (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a exponential) = a ^ n / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_rescale, coeff_exp, div_eq_mul_inv]

private lemma rescale_exp_mul (a b : ℝ) :
    PowerSeries.rescale a exponential * PowerSeries.rescale b exponential =
      PowerSeries.rescale (a + b) exponential := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_rescale_exp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q =>
      PowerSeries.coeff p (PowerSeries.rescale a exponential) *
      PowerSeries.coeff q (PowerSeries.rescale b exponential))]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac_ne, Finset.sum_mul, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_rescale_exp, coeff_rescale_exp]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hch]
  field_simp

private lemma rescale_exp_zero : PowerSeries.rescale (0 : ℝ) exponential = 1 := by
  ext n
  rw [coeff_rescale_exp, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [zero_pow (Nat.succ_ne_zero n)]

private lemma mul_inv_of_const_ne_zero (f : PowerSeries ℝ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 := by
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
  exact PowerSeries.mul_inv_cancel f (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hu))

private lemma rescale_inv_of_const_ne_zero (a : ℝ) (f : PowerSeries ℝ)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale a (f⁻¹) = (PowerSeries.rescale a f)⁻¹ := by
  have h1 : f * f⁻¹ = 1 := mul_inv_of_const_ne_zero f hf
  have h2 : PowerSeries.rescale a f * PowerSeries.rescale a (f⁻¹) = 1 := by
    rw [← map_mul, h1, map_one]
  have hf' : PowerSeries.constantCoeff (PowerSeries.rescale a f) ≠ 0 := by
    simpa [my_constantCoeff_rescale] using hf
  have h3 : PowerSeries.rescale a f * (PowerSeries.rescale a f)⁻¹ = 1 :=
    mul_inv_of_const_ne_zero _ hf'
  have hu : IsUnit (PowerSeries.rescale a f) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf')
  exact hu.mul_left_cancel (h2.trans h3.symm)

private lemma even_part_eq :
    minimaxEGF + PowerSeries.rescale (-1) minimaxEGF =
      PowerSeries.rescale sqrtTwo oddPartitionEGF +
      PowerSeries.rescale (-sqrtTwo) oddPartitionEGF := by
  set s : ℝ := sqrtTwo
  have hs2 : s ^ 2 = 2 := sqrtTwo_sq
  have hs_gt : 1 < s := by
    have h1 : (1 : ℝ) ^ 2 < s ^ 2 := by rw [hs2]; norm_num
    have h0 : 0 ≤ s := Real.sqrt_nonneg 2
    nlinarith
  set c : ℝ := 3 - 2 * s
  set E1 : PowerSeries ℝ := PowerSeries.rescale s exponential
  set Em1 : PowerSeries ℝ := PowerSeries.rescale (-s) exponential
  set E2 : PowerSeries ℝ := PowerSeries.rescale (2 * s) exponential
  set Em2 : PowerSeries ℝ := PowerSeries.rescale (-(2 * s)) exponential
  have hE1_mul : E1 * Em1 = 1 := by
    dsimp [E1, Em1]; rw [rescale_exp_mul, add_neg_cancel, rescale_exp_zero]
  have hE2_mul : E2 * Em2 = 1 := by
    dsimp [E2, Em2]; rw [rescale_exp_mul, add_neg_cancel, rescale_exp_zero]
  have hE1_sq : E1 * E1 = E2 := by
    dsimp [E1, E2]; rw [rescale_exp_mul, two_mul]
  have hEm1_sq : Em1 * Em1 = Em2 := by
    dsimp [Em1, Em2]; rw [rescale_exp_mul]; congr 1; ring
  set D1 : PowerSeries ℝ := 1 - C c * E2
  set D2 : PowerSeries ℝ := 1 - C c * Em2
  set U1 : PowerSeries ℝ := 1 - C (1 / 2 : ℝ) * (E1 - Em1)
  set U2 : PowerSeries ℝ := 1 - C (1 / 2 : ℝ) * (Em1 - E1)
  have hD1_c : PowerSeries.constantCoeff D1 ≠ 0 := by
    have hE2_0 : PowerSeries.constantCoeff E2 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    simp only [D1, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, hE2_0, mul_one, c]
    linarith
  have hD2_c : PowerSeries.constantCoeff D2 ≠ 0 := by
    have hEm2_0 : PowerSeries.constantCoeff Em2 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    simp only [D2, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, hEm2_0, mul_one, c]
    linarith
  have hU1_c : PowerSeries.constantCoeff U1 ≠ 0 := by
    have hE1_0 : PowerSeries.constantCoeff E1 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    have hEm1_0 : PowerSeries.constantCoeff Em1 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    simp only [U1, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, hE1_0, hEm1_0]
    norm_num
  have hU2_c : PowerSeries.constantCoeff U2 ≠ 0 := by
    have hE1_0 : PowerSeries.constantCoeff E1 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    have hEm1_0 : PowerSeries.constantCoeff Em1 = 1 := by
      rw [my_constantCoeff_rescale]; simpa using coeff_exp 0
    simp only [U2, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, hE1_0, hEm1_0]
    norm_num
  have hD1_inv : D1 * D1⁻¹ = 1 := mul_inv_of_const_ne_zero D1 hD1_c
  have hD2_inv : D2 * D2⁻¹ = 1 := mul_inv_of_const_ne_zero D2 hD2_c
  have hU1_inv : U1 * U1⁻¹ = 1 := mul_inv_of_const_ne_zero U1 hU1_c
  have hU2_inv : U2 * U2⁻¹ = 1 := mul_inv_of_const_ne_zero U2 hU2_c
  have hF_eq : minimaxEGF = C (s / 2) * (1 + C c * E2) * D1⁻¹ := rfl
  have hFm_eq : PowerSeries.rescale (-1) minimaxEGF = C (s / 2) * (1 + C c * Em2) * D2⁻¹ := by
    rw [hF_eq, map_mul, map_mul, map_add, map_one, map_mul,
      my_rescale_C, my_rescale_C, PowerSeries.rescale_rescale,
      rescale_inv_of_const_ne_zero (-1) D1 hD1_c]
    have hD1_res : PowerSeries.rescale (-1) D1 = D2 := by
      simp only [D1, D2, E2, Em2, map_sub, map_one, map_mul, my_rescale_C,
        PowerSeries.rescale_rescale]
      rw [show 2 * s * (-1 : ℝ) = -(2 * s) by ring]
    rw [hD1_res]
    rw [show 2 * s * (-1 : ℝ) = -(2 * s) by ring]
  have hG_c : PowerSeries.constantCoeff
      (1 - C (1 / 2 : ℝ) * (exponential - PowerSeries.rescale (-1) exponential)) ≠ 0 := by
    have h0 : PowerSeries.constantCoeff exponential = 1 := by simpa using coeff_exp 0
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      my_constantCoeff_rescale, h0]
    norm_num
  have hGp_eq : PowerSeries.rescale s oddPartitionEGF = U1⁻¹ := by
    unfold oddPartitionEGF
    rw [rescale_inv_of_const_ne_zero s _ hG_c]
    congr 1
    simp only [U1, E1, Em1, map_sub, map_one, map_mul, my_rescale_C,
      PowerSeries.rescale_rescale]
    rw [show (-1 : ℝ) * s = -s by ring]
  have hGm_eq : PowerSeries.rescale (-s) oddPartitionEGF = U2⁻¹ := by
    unfold oddPartitionEGF
    rw [rescale_inv_of_const_ne_zero (-s) _ hG_c]
    congr 1
    simp only [U2, E1, Em1, map_sub, map_one, map_mul, my_rescale_C,
      PowerSeries.rescale_rescale]
    rw [show (-1 : ℝ) * -s = s by ring]
  rw [hFm_eq, hF_eq, hGp_eq, hGm_eq]
  have huD1 : IsUnit D1 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hD1_c)
  have huD2 : IsUnit D2 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hD2_c)
  have huU1 : IsUnit U1 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hU1_c)
  have huU2 : IsUnit U2 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hU2_c)
  apply ((huD1.mul huD2).mul (huU1.mul huU2)).mul_left_cancel
  have hLHS :
      (D1 * D2 * (U1 * U2)) * (C (s / 2) * (1 + C c * E2) * D1⁻¹ + C (s / 2) * (1 + C c * Em2) * D2⁻¹) =
      C (s / 2) * ((1 + C c * E2) * D2 + (1 + C c * Em2) * D1) * (U1 * U2) := by
    calc (D1 * D2 * (U1 * U2)) * (C (s / 2) * (1 + C c * E2) * D1⁻¹ + C (s / 2) * (1 + C c * Em2) * D2⁻¹)
        = C (s / 2) * (1 + C c * E2) * D2 * (U1 * U2) * (D1 * D1⁻¹) +
          C (s / 2) * (1 + C c * Em2) * D1 * (U1 * U2) * (D2 * D2⁻¹) := by ring
      _ = C (s / 2) * ((1 + C c * E2) * D2 + (1 + C c * Em2) * D1) * (U1 * U2) := by
          rw [hD1_inv, hD2_inv]; ring
  have hRHS :
      (D1 * D2 * (U1 * U2)) * (U1⁻¹ + U2⁻¹) = (D1 * D2) * (U2 + U1) := by
    calc (D1 * D2 * (U1 * U2)) * (U1⁻¹ + U2⁻¹)
        = D1 * D2 * U2 * (U1 * U1⁻¹) + D1 * D2 * U1 * (U2 * U2⁻¹) := by ring
      _ = (D1 * D2) * (U2 + U1) := by rw [hU1_inv, hU2_inv]; ring
  rw [hLHS, hRHS]
  have hNum : (1 + C c * E2) * D2 + (1 + C c * Em2) * D1 = C (2 * (1 - c ^ 2)) := by
    dsimp only [D1, D2]
    have : (1 + C c * E2) * (1 - C c * Em2) + (1 + C c * Em2) * (1 - C c * E2) =
        2 - 2 * (C c) ^ 2 * (E2 * Em2) := by ring
    rw [this, hE2_mul, mul_one]
    simp only [map_mul, map_sub, map_pow, map_one, map_ofNat]
    ring
  have hDenD : D1 * D2 = C (1 + c ^ 2) - C c * (E2 + Em2) := by
    dsimp only [D1, D2]
    have : (1 - C c * E2) * (1 - C c * Em2) = 1 + (C c) ^ 2 * (E2 * Em2) - C c * (E2 + Em2) := by ring
    rw [this, hE2_mul, mul_one]
    simp only [map_add, map_pow, map_one]
  have hSumU : U2 + U1 = C (2 : ℝ) := by
    dsimp only [U1, U2]
    simp only [map_ofNat]
    ring
  have hDenU : U1 * U2 = C (3 / 2 : ℝ) - C (1 / 4 : ℝ) * (E2 + Em2) := by
    dsimp only [U1, U2]
    have : (1 - C (1 / 2 : ℝ) * (E1 - Em1)) * (1 - C (1 / 2 : ℝ) * (Em1 - E1)) =
        1 - C (1 / 2 : ℝ) ^ 2 * (E1 * E1 - 2 * (E1 * Em1) + Em1 * Em1) := by ring
    rw [this, hE1_sq, hEm1_sq, hE1_mul]
    rw [show C (3 / 2 : ℝ) = (1 : PowerSeries ℝ) + C (1 / 2 : ℝ) by
      rw [← map_one C, ← map_add]; congr 1; norm_num]
    rw [show C (1 / 2 : ℝ) ^ 2 = C (1 / 4 : ℝ) by rw [← map_pow]; congr 1; norm_num]
    rw [show C (1 / 2 : ℝ) = 2 * C (1 / 4 : ℝ) by
      rw [show (2 : PowerSeries ℝ) = C (2 : ℝ) from (map_ofNat C 2).symm, ← map_mul]; congr 1; norm_num]
    ring
  rw [hNum, hDenD, hSumU, hDenU]
  have hc1 : (s / 2) * (2 * (1 - c ^ 2)) * (3 / 2) = (1 + c ^ 2) * 2 := by
    dsimp only [c]
    nlinarith [hs2]
  have hc2 : (s / 2) * (2 * (1 - c ^ 2)) * (1 / 4) = c * 2 := by
    dsimp only [c]
    nlinarith [hs2]
  calc C (s / 2) * C (2 * (1 - c ^ 2)) * (C (3 / 2 : ℝ) - C (1 / 4 : ℝ) * (E2 + Em2))
      = C ((s / 2) * (2 * (1 - c ^ 2)) * (3 / 2)) -
        C ((s / 2) * (2 * (1 - c ^ 2)) * (1 / 4)) * (E2 + Em2) := by
          simp only [map_mul]; ring
    _ = C ((1 + c ^ 2) * 2) - C (c * 2) * (E2 + Em2) := by rw [hc1, hc2]
    _ = (C (1 + c ^ 2) - C c * (E2 + Em2)) * C (2 : ℝ) := by
          simp only [map_mul]; ring

private lemma main_proof : ∀ n : ℕ, 0 < n →
    minimaxCount (2 * n) = 2 ^ n * oddPartitionCount (2 * n) := by
  intro n _
  have h := congrArg (PowerSeries.coeff (2 * n)) even_part_eq
  simp only [map_add, PowerSeries.coeff_rescale] at h
  have hneg1 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  have hs2n : sqrtTwo ^ (2 * n) = (2 : ℝ) ^ n := by rw [pow_mul, sqrtTwo_sq]
  have hns2n : (-sqrtTwo) ^ (2 * n) = (2 : ℝ) ^ n := by
    rw [pow_mul, neg_sq, sqrtTwo_sq]
  rw [hneg1, hs2n, hns2n, one_mul] at h
  have hcoeff : PowerSeries.coeff (2 * n) minimaxEGF =
      (2 : ℝ) ^ n * PowerSeries.coeff (2 * n) oddPartitionEGF := by linarith
  unfold minimaxCount oddPartitionCount
  rw [hcoeff]
  ring

end OMA.P_oeis_a080795

theorem OMA.solution : type_of% @OMA.S_oeis_a080795.main :=
  OMA.P_oeis_a080795.main_proof
