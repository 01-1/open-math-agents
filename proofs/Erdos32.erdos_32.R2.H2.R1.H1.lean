import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1

/-!
Converts the pure-`ℕ` dyadic shell covering condition (for non-primes) and integer little-o bound
`M * ∑_{j ≤ k} |B j| ≤ k ^ 2` into `OMA.R_Erdos32_erdos_32_R2.H2`.
-/

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1.H1 := by
  open Filter Asymptotics in
  rintro ⟨B, hBsub, ⟨K₀, hBcov⟩, hBo⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k a ha
    exact Finset.mem_Ico.mpr (hBsub k a ha)
  · refine eventually_atTop.mpr ⟨K₀, fun k hk n hn => ?_⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, Or.inl rfl⟩
    · obtain ⟨p, hp', j, hj, a, ha, hnp⟩ := hBcov k hk n hlo hhi hp
      exact ⟨p, hp', Or.inr ⟨j, hj, a, ha, hnp⟩⟩
  · apply IsLittleO.of_bound
    intro ε hε
    let M : ℕ := ⌈(1 : ℝ) / ε⌉₊ + 1
    have hM1 : 1 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hinv : (1 : ℝ) / (M : ℝ) ≤ ε := by
      have hceil : (1 : ℝ) / ε ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(1 : ℝ) / ε⌉₊ ≤ M by omega))
      rw [div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hceil hε.le
      have heq : ε * ((1 : ℝ) / ε) = 1 := by field_simp [hε.ne']
      linarith
    obtain ⟨K, hK⟩ := hBo M hM1
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hnat : (M : ℝ) * ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast hK k hk
    have hdiv : ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) ≤ ((1 : ℝ) / (M : ℝ)) * (k : ℝ) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg _))
