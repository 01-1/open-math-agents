import OMAStatements.S_mo_55149
import Mathlib
open OMA.S_mo_55149

theorem OMA.solution : type_of% @OMA.S_mo_55149.main := by
  rintro ⟨m, hm⟩
  have hn := (hm (LinearEquiv.neg ℝ)).2 ⟨-1, by simp, by intro x; simp⟩
  have hz (x y : H) : m x y = 0 := by
    have h := hn x y
    change -(m x y) = m (-x) (-y) at h
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h
    have hh : (2 : ℝ) • (m x y) = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  let T : H ≃ₗ[ℝ] H := LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) (by norm_num))
  obtain ⟨q, hq, he⟩ := (hm T).1 (by intro x y; simp [hz])
  have e := he 1
  change (2 : ℝ) • (1 : H) = q * 1 at e
  rw [mul_one] at e
  rw [← e, two_smul] at hq
  norm_num [Quaternion.normSq_def] at hq
  change (4 : ℝ) = 1 at hq
  norm_num at hq
