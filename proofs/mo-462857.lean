import OMAStatements.S_mo_462857
import Mathlib

/-!
# MathOverflow 462857: expected sum of CRP arrival times

By linearity of expectation (swapping the two finite sums), the expected sum of first-occurrence
arrival times is `∑ᵢ (i + 1) · P(draw i is new) = ∑ᵢ (i + 1) · α / (α + i)`.
-/

open OMA.S_mo_462857

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  intro n Ω _ _ α w L h
  unfold IsCRPDiscoveryLaw at h
  obtain ⟨-, -, -, h4⟩ := h
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h4 i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring
