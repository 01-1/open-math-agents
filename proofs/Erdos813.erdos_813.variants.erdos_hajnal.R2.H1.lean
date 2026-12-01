import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

/-! The eventual integer bounds imply the real-power asymptotic bounds for `Erdos813.h`. -/

-- Credit: @deetilya
open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N₀, -, hbound⟩
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  constructor
  · refine isBigO_iff.mpr ⟨(C : ℝ) ^ (1 / 3 : ℝ), eventually_atTop.mpr ⟨N₀, ?_⟩⟩
    intro n hn
    have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hh₀ : (0 : ℝ) ≤ Erdos813.h n := Nat.cast_nonneg _
    have hle : (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ 3 := by
      exact_mod_cast (hbound n hn).1
    have hroot := Real.rpow_le_rpow hn₀ hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow hC (pow_nonneg hh₀ 3), ← Real.rpow_natCast_mul hh₀ 3,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hroot
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hn₀ (1 / 3)), Real.norm_natCast] using hroot
  · refine isBigO_iff.mpr ⟨(C : ℝ) ^ (1 / 2 : ℝ), eventually_atTop.mpr ⟨N₀, ?_⟩⟩
    intro n hn
    have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hh₀ : (0 : ℝ) ≤ Erdos813.h n := Nat.cast_nonneg _
    have hle : (Erdos813.h n : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
      exact_mod_cast (hbound n hn).2
    have hroot := Real.rpow_le_rpow (pow_nonneg hh₀ 2) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast_mul hh₀ 2, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one, Real.mul_rpow hC hn₀] at hroot
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hn₀ (1 / 2)), Real.norm_natCast] using hroot
