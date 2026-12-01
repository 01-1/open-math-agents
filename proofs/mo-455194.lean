import OMAStatements.S_mo_455194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (1, 1 + 3 * (|p.2 - p.1| ^ (2 / 3 : ℝ)))
  refine ⟨f, (0,0), (fun t => (t,t)), (fun t => (t,t+t^3)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f]; fun_prop (disch := norm_num)
  · norm_num [f]
  · norm_num [f, Real.zero_rpow]
  · rfl
  · norm_num
  · intro t
    simpa [f, Real.zero_rpow, show (2 / 3 : ℝ) ≠ 0 by norm_num] using (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  · intro t
    have h : (|t| ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
      rw [← Real.rpow_natCast_mul (abs_nonneg t)]
      norm_num [sq_abs]
    convert (hasDerivAt_id t).prodMk ((hasDerivAt_id t).add ((hasDerivAt_id t).pow 3)) using 1 <;> simp [f, h] <;> ring
  · intro t ht he
    have := congrArg Prod.snd he
    dsimp at this
    nlinarith [pow_pos ht 3]
