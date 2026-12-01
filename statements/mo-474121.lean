import Mathlib
/-! # Is the norm of first or second level of signature a convex function?
https://mathoverflow.net/questions/474121

Convexity is in the driving path (pointwise linear combinations). The first level is endpoint displacement. For the negative result it suffices to restrict to planar polygonal paths on three fixed consecutive time intervals, parametrized by their increments. Each segment contributes half its tensor square, and each ordered pair of distinct segments contributes the ordered tensor product.
-/
namespace OMA.S_mo_474121
abbrev Path3 := Fin 3 → Fin 2 → ℝ
noncomputable def second (x : Path3) (i j : Fin 2) : ℝ := (∑ k, x k i * x k j)/2 + x 0 i*x 1 j + x 0 i*x 2 j + x 1 i*x 2 j
noncomputable def one (x : Path3) := ∑ i, ∑ j, |second x i j|
noncomputable def two (x : Path3) := Real.sqrt (∑ i, ∑ j, (second x i j)^2)
theorem main : (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ConvexOn ℝ Set.univ (fun x : ℝ → E => ‖x 1 - x 0‖)) ∧ ¬ ConvexOn ℝ Set.univ one ∧ ¬ ConvexOn ℝ Set.univ two := by sorry
end OMA.S_mo_474121
