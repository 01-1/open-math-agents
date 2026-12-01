import OMAStatements.S_mo_324647
import Mathlib
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K _ hK x l e r hx he hr ι v a s hv ha hd
  have sym := hK.isSymmetric
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ‖⟪v i, K x - l • x⟫_ℂ‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hreal : starRingEnd ℂ (a i) = a i := by
        have h := sym (v i) (v i)
        change ⟪K (v i), v i⟫_ℂ = ⟪v i, K (v i)⟫_ℂ at h
        simpa [ha i hi, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 i] using h
      have h := sym (v i) x
      change ⟪K (v i), x⟫_ℂ = ⟪v i, K x⟫_ℂ at h
      rw [inner_sub_right, ← h, ha i hi, inner_smul_left, inner_smul_right, hreal, ← sub_mul, norm_mul, mul_pow]
      gcongr
      exact hd i hi
    _ ≤ ‖K x - l • x‖^2 := Orthonormal.sum_inner_products_le _ hv
    _ ≤ e^2 := by gcongr
