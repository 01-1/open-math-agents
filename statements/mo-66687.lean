import Mathlib

/-!
# Continuous bijections from [0,1] onto (0,1) for finer topologies on the reals

Source: https://mathoverflow.net/questions/66687
Credit: @t1c1

The asker considers topologies on the reals that refine the usual one (open intervals stay
open) and admit a continuous bijection from [0,1] onto (0,1), both with the subspace topology,
and conjectures that such a topology must make 0, 1 and the terms of some strictly decreasing
sequence in (0,1) isolated points. `main` states that conjecture. A topology is a term
`τ : TopologicalSpace ℝ`; continuity of the bijection `f` is `ContinuousOn f (Set.Icc 0 1)` for
`τ` (the same as continuity into (0,1), since `f` maps into (0,1)); a point `p` is isolated
when the singleton `{p}` is `τ`-open.
-/

namespace OMA.S_mo_66687

theorem main :
    ∀ τ : TopologicalSpace ℝ,
      (∀ a b : ℝ, @IsOpen ℝ τ (Set.Ioo a b)) →
      (∃ f : ℝ → ℝ, Set.BijOn f (Set.Icc 0 1) (Set.Ioo 0 1) ∧
        @ContinuousOn ℝ ℝ τ τ f (Set.Icc 0 1)) →
      @IsOpen ℝ τ {0} ∧ @IsOpen ℝ τ {1} ∧
        ∃ x : ℕ → ℝ, StrictAnti x ∧ ∀ n, x n ∈ Set.Ioo 0 1 ∧ @IsOpen ℝ τ {x n} := by
  sorry

end OMA.S_mo_66687
