import Mathlib

/-! # Is the volume of the image of the moment map an invariant of a symplectic toric manifold?
https://mathoverflow.net/questions/473190

Use the Delzant-polytope formulation of the question. Every positive coordinate rectangle is Delzant: at each vertex the primitive edge directions are the two signed coordinate vectors. These are the moment polygons of products of two independently scaled toric spheres. We exhibit a family of equal-volume polygons not related by integral affine transformations (even allowing singular integer matrices).
-/
namespace OMA.S_mo_473190
abbrev Plane := Fin 2 → ℝ
def rect (a b : ℝ) : Set Plane := Set.Icc 0 ![a,b]
theorem main : ∀ r : ℝ, 1 < r →
  MeasureTheory.volume (rect 1 1) = MeasureTheory.volume (rect (1/r) r) ∧
  ¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (t : Plane),
    (fun x : Plane => (A.map (Int.cast : ℤ → ℝ)).mulVec x + t) '' rect 1 1 = rect (1/r) r := by sorry
end OMA.S_mo_473190
