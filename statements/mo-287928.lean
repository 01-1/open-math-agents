import Mathlib
/-! # Find eigenvalues with given multiplicity in presence of errors
https://mathoverflow.net/questions/287928

Criterion: least squared change of the three measured eigenvalues, allowing arbitrary matching to a spectrum with one double root. Label the closest pair x,y. -/
namespace OMA.S_mo_287928
open Polynomial
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def spectrum (A : M) (x y z : ℝ) : Prop := A.charpoly = (X - C x) * (X - C y) * (X - C z)
def cost (x y z a b : ℝ) := (x-a)^2 + (y-a)^2 + (z-b)^2
theorem main : ∀ (A₀ E : M) (u v x y z : ℝ), A₀.IsSymm → spectrum A₀ u u v → u ≠ v → spectrum (A₀+E) x y z → x ≠ y → x ≠ z → y ≠ z → (x-y)^2 ≤ (x-z)^2 → (x-y)^2 ≤ (y-z)^2 →
 let m := (x+y)/2
 m ≠ z ∧ ∀ a b : ℝ, a ≠ b → cost x y z m z ≤ min (cost x y z a b) (min (cost x z y a b) (cost y z x a b)) := by sorry
end OMA.S_mo_287928
