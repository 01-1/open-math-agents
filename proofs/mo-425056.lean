import OMAStatements.S_mo_425056
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s hs
  congr 1
  let f := fun k : ℕ => (-1 : ℂ)^k / (k + 1 : ℂ)^(s - 1)
  change (∑ n ∈ range (K + 2), (1 / (n + 1 : ℂ)) * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * f k) = _
  calc
    _ = ∑ n ∈ range (K + 2), ∑ k ∈ range (K + 2), f k * ((n.choose k : ℂ) / (n + 1 : ℂ)) := by
      apply sum_congr rfl
      intro n hn
      have hN := mem_range.mp hn
      rw [mul_sum]
      apply Eq.trans (sum_subset (s₂ := range (K + 2)) (range_mono (by omega)) ?_)
      · apply sum_congr rfl
        intros
        ring
      · intro k hk hk'
        have h : n < k := by simp only [mem_range] at hk'; omega
        simp [Nat.choose_eq_zero_of_lt h]
    _ = _ := by rw [sum_comm]; simp only [mul_sum, f]
