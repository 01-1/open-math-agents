import Mathlib

/-!
# A counterexample to the proposed magnitude bound for quiver algebras

Source: https://mathoverflow.net/questions/342872

We give the negative answer in the smaller class of algebras obtained by
killing all paths of length two. For an arrow multiplicity matrix `a`, the
surviving basis paths from `i` to `j` are the stationary path when `i = j`
and the `a i j` arrows. Their spans are the corners of the algebra and their
dimensions give its Cartan matrix, up to the choice of transpose convention.

Bounding the lengths of all paths in the underlying quiver certifies finite
global dimension: in the radical-square-zero algebra the kernel of the
projective cover of a simple is the sum of the simples at the ends of its
outgoing arrows. Iterating gives one summand per directed path. See also
Chuang, King and Leinster, *On the magnitude of a finite dimensional algebra*,
§4, https://arxiv.org/abs/1505.04281.
-/

namespace OMA.S_mo_342872

abbrev ArrowCounts (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

abbrev quiverOf {n : ℕ} (a : ArrowCounts n) : Quiver (Fin n) :=
  ⟨fun i j => Fin (a i j)⟩

def boundedPathLengths {n : ℕ} (a : ArrowCounts n) : Prop :=
  letI := quiverOf a
  ∃ d : ℕ, ∀ (i j : Fin n) (p : Quiver.Path i j), p.length ≤ d

/-- The actual quiver paths surviving in the quotient by the square of the arrow ideal. -/
abbrev ShortPath {n : ℕ} (a : ArrowCounts n) (i j : Fin n) :=
  let _ := quiverOf a
  {p : Quiver.Path i j // p.length ≤ 1}

/-- Coordinates in the path basis of the radical-square-zero algebra over ℂ. -/
abbrev UnderlyingSpace {n : ℕ} (a : ArrowCounts n) :=
  (Σ ij : Fin n × Fin n, ShortPath a ij.1 ij.2) → ℂ

noncomputable def cartan {n : ℕ} (a : ArrowCounts n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => Module.finrank ℂ (ShortPath a i j → ℂ)

noncomputable def magnitude {n : ℕ} (a : ArrowCounts n) : ℚ :=
  ∑ i, ∑ j, (cartan a)⁻¹ i j

/-- Is magnitude bounded by dimension for every quiver algebra of finite
global dimension? A counterexample already exists among radical-square-zero
algebras on finite acyclic quivers. -/
theorem main : ∃ (n : ℕ) (a : ArrowCounts n), boundedPathLengths a ∧
    (Module.finrank ℂ (UnderlyingSpace a) : ℚ) < magnitude a := by
  sorry

end OMA.S_mo_342872
