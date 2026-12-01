import OMAStatements.S_mo_142323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142323.main := by
  let f : ℝ → ℝ := fun x => if x < 0 then 1 else -1
  refine ⟨f, 4, 1/2, 2, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  · intro x y h
    have hb : dist (f x) (f y) ≤ 2 := by
      dsimp [f]; split <;> split <;> norm_num [Real.dist_eq]
    linarith
  · intro x n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hr : f^[k+1] x = 1 ∨ f^[k+1] x = -1 := by
      rw [Function.iterate_succ_apply']; dsimp [f]; split <;> simp
    rw [Function.iterate_succ_apply' f (k+1)]
    rcases hr with h | h <;> rw [h] <;> norm_num [f, Real.dist_eq]
