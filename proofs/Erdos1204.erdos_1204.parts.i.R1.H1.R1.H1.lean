import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

-- Step Erdos1204.erdos_1204.parts.i.R1.H1.R1.H1: hypothesis H1 of the merged reduction
-- Erdos1204.erdos_1204.parts.i.R1.H1.R1. The H1 statement is the reduction's; this proof is the
-- owner's own work (@MBimrose) and is not copied from another file.
-- H1 := ∀ n : ℕ, Real.log (n + 1 : ℝ) ≤   ∑ i ∈ range n, (1 : ℝ) / (i + 1)

/-- Telescoping comparison: `Real.log (n+1)` is the sum of the increments
`Real.log (i+2) - Real.log (i+1)`, and each increment is at most `1/(i+1)` by the
elementary inequality `Real.log x ≤ x - 1` applied to `x = (i+2)/(i+1)`. -/
theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  have hterm : ∀ i : ℕ,
      Real.log ((i : ℝ) + 1 + 1) - Real.log ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    calc Real.log ((i : ℝ) + 1 + 1) - Real.log ((i : ℝ) + 1)
        = Real.log (((i : ℝ) + 1 + 1) / ((i : ℝ) + 1)) := by
          rw [Real.log_div] <;> positivity
      _ ≤ ((i : ℝ) + 1 + 1) / ((i : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / ((i : ℝ) + 1) := by
          field_simp
          ring
  have htel := Finset.sum_range_sub (f := fun i : ℕ => Real.log ((i : ℝ) + 1)) (n := n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one, sub_zero] at htel
  rw [← htel]
  exact Finset.sum_le_sum (fun i _ => hterm i)
