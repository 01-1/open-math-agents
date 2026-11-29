import OMAStatements.S_oeis_a322108

namespace OMA.S_oeis_a322108

private theorem cumulative_succ (n : ℕ) :
    cumulative (n + 1) = cumulative n + (n + 2) / 2 := by
  simp [cumulative, Finset.sum_range_succ]

private theorem halve (k r : ℕ) : (2 * k + r) / 2 = k + r / 2 := by omega

private theorem cumulative_even (k : ℕ) : cumulative (2 * k) = k * (k + 1) := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, cumulative_succ, cumulative_succ, ih]
      rw [show (2 * k + 1 + 2) / 2 = k + 1 by omega, show (2 * k + 2) / 2 = k + 1 by omega]
      ring

private theorem cumulative_odd (k : ℕ) : cumulative (2 * k + 1) = (k + 1) ^ 2 := by
  rw [cumulative_succ, cumulative_even, show (2 * k + 2) / 2 = k + 1 by omega]
  ring

private theorem cumulative_closed (n : ℕ) :
    cumulative n = ((n + 1) / 2) * ((n + 2) / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [cumulative_even, halve, halve]
    simp
  · rw [cumulative_odd, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 2) / 2 = k + 1 by omega]
    ring

private theorem cumulative_split (k r : ℕ) :
    cumulative (2 * k + r) = (k + (r + 1) / 2) * (k + (r + 2) / 2) := by
  rw [cumulative_closed, show (2 * k + r + 1) / 2 = k + (r + 1) / 2 by omega,
      show (2 * k + r + 2) / 2 = k + (r + 2) / 2 by omega]

private theorem steps_four (k r : ℕ) :
    steps (4 * k + r) = 2 * (4 * k^2 + (2 * r + 1) * k) + r * (r + 1) / 2 := by
  unfold steps
  rw [show (4 * k + r) * (4 * k + r + 1) =
      2 * (2 * (4 * k^2 + (2 * r + 1) * k)) + r * (r + 1) by ring, halve]

private theorem correction_four (k r : ℕ) : correction (4 * k + r) = correction r := by
  unfold correction
  rw [show (4 * k + r) % 4 = r % 4 by omega]

end OMA.S_oeis_a322108

open OMA.S_oeis_a322108

theorem OMA.solution : type_of% @OMA.S_oeis_a322108.main := by
  intro n positive
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4 * k + r + 1 :=
    ⟨(n - 1) / 4, (n - 1) % 4, by omega, by omega⟩
  simp only [distance, Nat.add_sub_cancel]
  interval_cases r <;>
    simp only [Nat.add_assoc, steps_four, correction_four] <;>
    simp only [cumulative_split] <;>
    norm_num [correction] <;>
    push_cast <;>
    ring
