import OMAStatements.S_mo_335960

namespace OMA.X_mo_335960
open OMA.S_mo_335960

theorem key : ∀ (n : ℕ) (x : ℝ), 2 ≤ x →
    fraction n x = partialSum (n+1) +
      1/((n+1).factorial : ℝ) * (x-1)/(((n+1 : ℕ) : ℝ)*x+1-((n+1 : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.sum_range_zero]
    have hx0 : x ≠ 0 := by linarith
    norm_num
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hy : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by
      have hx0 : 0 < x := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hx0]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [fraction, ih _ hy]
    rw [partialSum, partialSum, Finset.sum_range_succ _ (n + 2)]
    have hx0 : x ≠ 0 := by linarith
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hD : (n + 2 : ℝ) * x - (n + 1) ≠ 0 := by nlinarith
    have hkey : ((n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1) /
        (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - ((n + 1 : ℕ) : ℝ)) =
        ((n + 3) * x - (n + 2)) / ((n + 2) * ((n + 2) * x - (n + 1))) := by
      have hE : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - ((n + 1 : ℕ) : ℝ)
          = (n + 2) * ((n + 2) * x - (n + 1)) / x := by
        push_cast; field_simp; ring
      have hN : (n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1 = ((n + 3) * x - (n + 2)) / x := by
        field_simp; ring
      rw [hE, hN, div_div_div_cancel_right₀ hx0]
    rw [mul_div_assoc, hkey, mul_div_assoc]
    generalize hS : ∑ i ∈ Finset.range (n + 1 + 1), 1 / (i.factorial : ℝ) = S
    have hf : ((n + 2).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [show n + 1 + 1 = n + 2 by ring, hf]
    have hf1 : ((n+1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) = (n + 2) * x - (n + 1) := by
      push_cast; ring
    rw [h2]
    have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (n + 2) * x - (n + 1) := ⟨_, rfl⟩
    rw [← hDdef] at hD ⊢
    field_simp
    rw [hDdef]
    ring

end OMA.X_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n x hx
  exact OMA.X_mo_335960.key n x hx
