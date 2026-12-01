import OMAStatements.S_mo_499043

/-!
Proof of `mo-499043`: if all frequencies in coordinate `j` are integer multiples
of a nonzero `β : ℂ`, then `(2πi / β) e_j` is a nonzero common period whose
integer multiples are distinct common zeros.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499043.main := by
  intro n m r a b index j β hβ hfreq hzero
  let c : ℂ := (2 * Real.pi * Complex.I) / β
  have hc : c ≠ 0 := by
    simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hβ]
  let v : Fin n → ℂ := fun t => if t = j then c else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have hvj := congr_fun h j
    simp [v, hc] at hvj
  have hexp : ∀ i q, Complex.exp (b i q * v (index i q)) = 1 := by
    intro i q
    by_cases hq : index i q = j
    · obtain ⟨k, hk⟩ := hfreq i q hq
      have harg : b i q * v (index i q) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [v, hq, ↓reduceIte, c, hk]
        field_simp [hβ]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    · simp [v, hq]
  have hper : ∀ i, Function.Periodic (OMA.S_mo_499043.exponentialSum a b index i) v := by
    intro i z
    dsimp only [OMA.S_mo_499043.exponentialSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Pi.add_apply, mul_add, Complex.exp_add, hexp i q, mul_one]
  refine ⟨v, hv_ne, hper, ?_, ?_⟩
  · intro k₁ k₂ h
    have hj := congr_fun h j
    simp only [Pi.smul_apply, zsmul_eq_mul, v, ↓reduceIte] at hj
    exact Int.cast_injective (mul_right_cancel₀ hc hj)
  · intro k i
    have hkv : OMA.S_mo_499043.exponentialSum a b index i (k • v) =
        OMA.S_mo_499043.exponentialSum a b index i 0 := by
      dsimp only [OMA.S_mo_499043.exponentialSum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : index i q = j
      · obtain ⟨k₀, hk₀⟩ := hfreq i q hq
        have harg : b i q * (k • v) (index i q) = ((k₀ * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [Pi.smul_apply, zsmul_eq_mul, v, hq, ↓reduceIte, c, hk₀, Int.cast_mul]
          field_simp [hβ]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        simp
      · simp [v, hq]
    rw [hkv, hzero i]
