import OMAStatements.S_oeis_a105876

open OMA.S_oeis_a105876

theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro h
  have hsq : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨b, hb⟩
    nlinarith [mul_self_nonneg b]
  have hmax (k : ℕ) (hk : ∃ b : ℤ, b ^ k = -4) : k ≤ 1 := by
    obtain ⟨b, hb⟩ := hk
    by_contra! hlarge
    by_cases h2 : k = 2
    · subst k
      nlinarith [sq_nonneg b]
    have h3 : 3 ≤ k := by omega
    have habs : b.natAbs ^ k = 4 := by
      simpa using congrArg Int.natAbs hb
    have hb2 : 2 ≤ b.natAbs := by
      by_contra! hsmall
      have hcase : b.natAbs = 0 ∨ b.natAbs = 1 := by omega
      rcases hcase with hzero | hone
      · simp [hzero, show k ≠ 0 by omega] at habs
      · simp [hone] at habs
    have h8 : 2 ^ 3 ≤ b.natAbs ^ k :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) h3).trans (Nat.pow_le_pow_left hb2 k)
    omega
  have hone : Squarefree (-1 : ℤ) := IsUnit.squarefree (by simp)
  have hdens : artinDensity 1 (-1) = artinConstant := by
    norm_num [artinDensity]
    unfold artinFactor artinConstant
    exact congrArg tprod (funext fun q => by
      have hq : ¬ (q : ℕ) ∣ 1 := by simpa using q.property.ne_one
      simp [hq])
  rw [← hdens]
  exact h (-4) 1 (-1) 2 (by norm_num) hsq ⟨-4, by norm_num⟩ hmax hone (by norm_num)
