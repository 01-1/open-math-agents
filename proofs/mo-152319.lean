import OMAStatements.S_mo_152319

namespace OMA.X_mo_152319

theorem I1 (a b y x : ℝ) (ha : 1 < a) (hb : 1 < b) (hyx : y ≤ x) :
    (∫ s in y..x, (s - y) ^ (a + b - 1) * (b * s + a * y)) =
      b * (x - y) ^ (a + b + 1) / (a + b + 1) + y * (x - y) ^ (a + b) := by
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt
      (fun s => b * (s - y) ^ (a + b + 1) / (a + b + 1) + y * (s - y) ^ (a + b))
      ((s - y) ^ (a + b - 1) * (b * s + a * y)) s := by
    intro s _
    have h1 := ((hasDerivAt_id' s).sub_const y).rpow_const (p := a + b + 1) (Or.inr (by linarith))
    have h2 := ((hasDerivAt_id' s).sub_const y).rpow_const (p := a + b) (Or.inr (by linarith))
    refine (((h1.const_mul b).div_const (a + b + 1)).add (h2.const_mul y)).congr_deriv ?_
    have e1 : a + b + 1 - 1 = (a + b - 1) + 1 := by ring
    rw [e1]
    by_cases hs : s - y = 0
    · rw [hs, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
    · rw [Real.rpow_add_one hs]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp only [sub_self, Real.zero_rpow (show a + b + 1 ≠ 0 by linarith),
      Real.zero_rpow (show a + b ≠ 0 by linarith)]
    ring
  · apply Continuous.intervalIntegrable
    exact ((continuous_id.sub continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))).mul (by fun_prop)

theorem I2 (a b y x : ℝ) (ha : 1 < a) (hb : 1 < b) (hyx : y ≤ x) :
    (∫ s in y..x, (x - s) ^ (a + b - 1) * (b * x + a * s)) =
      x * (x - y) ^ (a + b) - a * (x - y) ^ (a + b + 1) / (a + b + 1) := by
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt
      (fun s => -(x * (x - s) ^ (a + b)) + a * (x - s) ^ (a + b + 1) / (a + b + 1))
      ((x - s) ^ (a + b - 1) * (b * x + a * s)) s := by
    intro s _
    have h1 := ((hasDerivAt_id' s).const_sub x).rpow_const (p := a + b + 1) (Or.inr (by linarith))
    have h2 := ((hasDerivAt_id' s).const_sub x).rpow_const (p := a + b) (Or.inr (by linarith))
    refine (((h2.const_mul x).neg).add ((h1.const_mul a).div_const (a + b + 1))).congr_deriv ?_
    have e1 : a + b + 1 - 1 = (a + b - 1) + 1 := by ring
    rw [e1]
    by_cases hs : x - s = 0
    · rw [hs, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
    · rw [Real.rpow_add_one hs]
      have : s = x - (x - s) := by ring
      field_simp
      rw [this]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp only [sub_self, Real.zero_rpow (show a + b + 1 ≠ 0 by linarith),
      Real.zero_rpow (show a + b ≠ 0 by linarith)]
    ring
  · apply Continuous.intervalIntegrable
    exact ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by linarith))).mul (by fun_prop)

end OMA.X_mo_152319

open OMA.X_mo_152319 in
theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  refine ⟨fun x y => (x - y) ^ (a + b - 1) * (b * x + a * y), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    apply ContDiff.mul
    · have : ContDiff ℝ 1 (fun t : ℝ => t ^ (a + b - 1)) :=
        Real.contDiff_rpow_const_of_le (by norm_num; linarith)
      exact this.comp (by fun_prop)
    · fun_prop
  · intro x _ _
    simp [Real.zero_rpow (show a + b - 1 ≠ 0 by linarith)]
  · intro x y hy hyx hx
    rw [I1 a b y x ha hb hyx, I2 a b y x ha hb hyx]
    rcases eq_or_lt_of_le hyx with h | h
    · subst h
      simp [Real.zero_rpow (show a + b - 1 ≠ 0 by linarith)]
    · have ht : x - y ≠ 0 := by linarith
      have e1 : (x - y) ^ (a + b) = (x - y) ^ (a + b - 1) * (x - y) := by
        rw [← Real.rpow_add_one ht]; ring_nf
      have e2 : (x - y) ^ (a + b + 1) = (x - y) ^ (a + b - 1) * (x - y) * (x - y) := by
        rw [← Real.rpow_add_one ht, ← Real.rpow_add_one ht]; ring_nf
      rw [e1, e2]
      have : a + b + 1 ≠ 0 := by linarith
      field_simp
      ring
  · rintro ⟨C, hC⟩
    have h1 := hC 1 0 le_rfl zero_le_one le_rfl
    have h2 := hC (1/2) 0 le_rfl (by norm_num) (by norm_num)
    simp only [sub_zero, Real.one_rpow, mul_zero, add_zero, one_mul, mul_one] at h1 h2
    have hp : (0:ℝ) < (1/2) ^ (a + b - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← h1] at h2
    have : b * (1/2) = b := by
      have := mul_left_cancel₀ hp.ne' (h2.trans (mul_comm _ _))
      linarith [this]
    linarith
