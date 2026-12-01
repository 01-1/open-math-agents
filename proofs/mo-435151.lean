import OMAStatements.S_mo_435151
import Mathlib
open OMA.S_mo_435151
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  classical
  intro k n hk x hx strict t
  constructor
  · rintro ⟨v,hv,ht⟩
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let c := |v j|⁻¹
    have hc : 0 < c := inv_pos.mpr (abs_pos.mpr hj)
    refine ⟨_,ht,j,decide (0 < v j),fun l => c * v l, ?_, ?_⟩
    · dsimp [c]
      rcases lt_or_gt_of_ne hj with h | h
      · simp [not_lt.mpr h.le, abs_of_neg h, hj]
      · simp [h, abs_of_pos h, hj]
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      simp only [mul_assoc, ← Finset.mul_sum]
      cases strict <;> simp [side] at h ⊢
      · exact mul_nonneg hc.le h
      · exact mul_pos hc h
  · rintro ⟨S,ht,j,s,w,hw,hs⟩
    refine ⟨w,?_, ht.trans (Finset.card_le_card ?_)⟩
    · intro h
      subst w
      cases s <;> norm_num at hw
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩
