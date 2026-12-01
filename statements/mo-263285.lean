import Mathlib

/-! # Optimally placing rectangles with obstacles
Source: https://mathoverflow.net/questions/263285

Counterexample family with no fixed obstacles and two closed, full-height
rectangles of equal width `w`. Full height forces both center ordinates to be
1/2, so the horizontal center segment realizes the unobstructed L1 distance
`|x-y|` (there is no third rectangle). -/
namespace OMA.S_mo_263285

def rect (w x : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (x - w / 2) (x + w / 2) ×ˢ Set.Icc 0 1

def placement (w x y : ℝ) : Prop :=
  x ∈ Set.Icc (w/2) (1-w/2) ∧ y ∈ Set.Icc (w/2) (1-w/2) ∧ Disjoint (rect w x) (rect w y)

/-- Feasible placements exist but none minimizes the single pair distance. -/
theorem main : ∀ w : ℝ, 0 < w → w < 1/2 →
    (∃ x y, placement w x y) ∧
    ¬ ∃ x y, placement w x y ∧ ∀ a b, placement w a b → |x-y| ≤ |a-b| := by sorry

end OMA.S_mo_263285
