import OMAStatements.S_oeis_a292689
import Mathlib

open OMA.S_oeis_a292689

theorem OMA.solution : type_of% @OMA.S_oeis_a292689.main := by
  have key : ∀ m i j, (i + j = (3 ^ m - 1) / 2 ∨ i + j + 1 = (3 ^ m - 1) / 2) → black i j := by
    intro m
    induction m with
    | zero => intro i j h; rw [black, dif_pos (by omega)]
    | succ m ih =>
      intro i j h
      have := Nat.one_le_pow m 3 (by norm_num)
      have := Nat.odd_iff.mp ((show Odd 3 by decide).pow (n := m))
      rw [pow_succ] at h
      rw [black]
      split_ifs
      · rfl
      · simp [ih (i / 3) (j / 3) (by omega)] <;> omega
  intro m hm
  have := Nat.le_self_pow (by omega : m ≠ 0) 3
  have s : ∀ n, n ≤ (3 ^ m - 1) / 2 + 1 → (3 ^ m - 1) / 2 ≤ n →
      a n = ∑ k ∈ Finset.range n, 2 ^ k := fun n h1 h2 =>
    Finset.sum_congr rfl fun k hk => if_pos (key m _ _ (by simp at hk; omega))
  rw [s, s, Finset.sum_range_succ', Finset.mul_sum]
  · simp [pow_succ']
  all_goals omega
