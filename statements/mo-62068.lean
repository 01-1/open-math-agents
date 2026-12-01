import Mathlib

/-! # What is the space of variations for variable endpoints problems?
https://mathoverflow.net/questions/62068

Represent a C¹ graph on a nondegenerate compact interval by its restriction. The
obstruction uses only the domain part of addition, so applies irrespective of
how the summands are extended before taking their pointwise sum.
-/
namespace OMA.S_mo_62068
structure Graph where
  left : ℝ
  right : ℝ
  ordered : left < right
  val : Set.Icc left right → ℝ
  smooth : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Set.Icc left right) ∧ ∀ x, val x = F x

/-- Even the additive group laws are impossible when the domain of a sum
is the interval hull of the two domains. -/
theorem main : ¬ ∃ s : AddCommGroup Graph, ∀ f g : Graph,
    (s.add f g).left = min f.left g.left ∧ (s.add f g).right = max f.right g.right := by sorry
end OMA.S_mo_62068
