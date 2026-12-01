import Mathlib
/-! # A metric on Homeo([0,1])
https://mathoverflow.net/questions/240051
The disagreement-measure (uniform) distance is a genuine metric.
-/
namespace OMA.S_mo_240051
open MeasureTheory
abbrev I := Set.Icc (0 : ℝ) 1
abbrev H := I ≃ₜ I
theorem main : ∃ m : MetricSpace H, ∀ f g : H, m.dist f g = volume.real {x : I | f x ≠ g x} := by sorry
end OMA.S_mo_240051
