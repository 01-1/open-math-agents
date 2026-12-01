import OMAStatements.S_mo_130670
import Mathlib
open Matrix
open scoped BigOperators
 theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  intro n hn A D p S β M hA hp hc hM hm hout hin
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  let v (q : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q.1 (D q.1 q.2 * p q.2)
  have he : (WithLp.toLp 2 (D.mulVec p) : EuclideanSpace ℝ (Fin n)) = ∑ q ∈ S, v q := by
    have hu : ∑ q ∈ S, v q = ∑ q : Fin n × Fin n, v q := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      simp [v, hout q.1 q.2 hq]
    rw [hu, Fintype.sum_prod_type]
    ext i
    simp only [v, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  rw [he]
  calc
    _ ≤ ∑ q ∈ S, ‖v q‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ S, 2*M := by
      apply Finset.sum_le_sum
      intro q hq
      rcases q with ⟨i,j⟩
      have h := hm i j
      simp only [v, EuclideanSpace.norm_single, Real.norm_eq_abs]
      rcases hin i j hq with hh|hh|hh
      · rw [hh, neg_mul, abs_neg]
        linarith
      · rw [hh]
        calc
          |(-2 * A i j) * p j| = 2 * |A i j * p j| := by
            rw [show (-2 : ℝ) * A i j * p j = -2 * (A i j * p j) by ring]
            rw [abs_mul, abs_neg]
            norm_num
          _ ≤ 2 * M := by linarith
      · rw [hh]
        linarith
    _ ≤ (β : ℝ) * (2*M) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
