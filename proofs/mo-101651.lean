import OMAStatements.S_mo_101651

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hdet
  have hsol : A *ᵥ (A.det⁻¹ • A.cramer c) = c := by
    rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have huniq : ∀ x : {j : Fin n // j ≠ i} → ℝ, A *ᵥ x = c →
      ∀ j : {j : Fin n // j ≠ i}, x j = A.det⁻¹ * (A.updateCol j c).det := by
    intro x hx j
    have hdiff : A *ᵥ (x - A.det⁻¹ • A.cramer c) = 0 := by
      rw [mulVec_sub, hx, hsol, sub_self]
    have hzero : x - A.det⁻¹ • A.cramer c = 0 := eq_zero_of_mulVec_eq_zero hdet hdiff
    have hj := congrFun (sub_eq_zero.mp hzero) j
    simpa [Pi.smul_apply, smul_eq_mul, cramer_apply] using hj
  constructor
  · rintro ⟨x, hx, hnonneg⟩ j
    have hj := huniq x hx j
    have hxj : 0 ≤ x j := hnonneg j
    rw [hj] at hxj
    have hsq : 0 ≤ (A.det * A.det) * (A.det⁻¹ * (A.updateCol j c).det) :=
      mul_nonneg (mul_self_nonneg A.det) hxj
    have heq : (A.det * A.det) * (A.det⁻¹ * (A.updateCol j c).det) =
        A.det * (A.updateCol j c).det := by
      field_simp [hdet]
    linarith
  · intro hprod
    refine ⟨A.det⁻¹ • A.cramer c, hsol, fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, cramer_apply]
    have hdiv : 0 ≤ (A.det * (A.updateCol j c).det) / (A.det * A.det) :=
      div_nonneg (hprod j) (mul_self_nonneg A.det)
    have heq : (A.det * (A.updateCol j c).det) / (A.det * A.det) =
        A.det⁻¹ * (A.updateCol j c).det := by
      field_simp [hdet]
    linarith
