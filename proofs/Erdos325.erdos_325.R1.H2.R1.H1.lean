import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

-- Step Erdos325.erdos_325.R1.H2.R1.H1: hypothesis H1 of reduction Erdos325.erdos_325.R1.H2.R1
-- Credit: @palvimaki

/-- An integer moment with one power saved gives a real bound with the power `1 / m` saved. -/
private lemma moment_root (s A n m : ℕ) (hm : 1 ≤ m)
    (h : s ^ m ≤ A ^ m * n ^ (3 * m - 1)) :
    (s : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ ((3 : ℝ) - 1 / (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : ((3 : ℝ) - 1 / (m : ℝ)) * (m : ℝ) = ((3 * m - 1 : ℕ) : ℝ) := by
    have h3 : 1 ≤ 3 * m := by omega
    rw [Nat.cast_sub h3]
    push_cast
    field_simp
  have key : ((A : ℝ) * (n : ℝ) ^ ((3 : ℝ) - 1 / (m : ℝ))) ^ m = (A : ℝ) ^ m * (n : ℝ) ^ (3 * m - 1) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn _ m, hexp, Real.rpow_natCast]
  refine le_of_pow_le_pow_left₀ hm0 (by positivity) ?_
  rw [key]
  exact_mod_cast h

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  intro f h
  obtain ⟨m, A, hm, h⟩ := h
  have hm0 : m ≠ 0 := by omega
  refine ⟨(1 : ℝ) / (m : ℝ), by positivity, (A : ℝ), fun B => ?_⟩
  have hA : A * B ^ (3 * m - 1) ≤ A ^ m * B ^ (3 * m - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow hm0 A)
  exact moment_root (f B) A B m hm ((h B).trans hA)
