import FormalConjectures.ErdosProblems.«395»

-- Original proof: @ldy985. Squared-inequality simplification follows PR #99638.
-- Credit: @uchiha-asha
theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.one := by
  rintro ⟨c, hc, h⟩
  let z : Fin 2 → ℂ := ![1, Complex.I]
  have k := h 2 (by decide) z (by intro i; fin_cases i <;> simp [z])
  have hz : Erdos395.signedSumCount z 1 ≠ 0 := by
    intro hz
    norm_num [hz] at k
    linarith
  obtain ⟨ε, hs, hle⟩ := Set.nonempty_of_ncard_ne_zero hz
  have he (i) : (ε i : ℝ) ^ 2 = 1 := by
    rcases hs i with h | h <;> norm_num [h]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  norm_num [z, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, ← sq, he] at hsq
