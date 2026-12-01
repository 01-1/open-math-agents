import Mathlib
/-! # Question on effective Mordell conjecture
Source: https://mathoverflow.net/questions/185349

The smooth plane case: a smooth projective plane curve of degree `d` has genus `(d-1)(d-2)/2`, so genus at least two means degree at least four. A counterexample in this class suffices. In characteristic zero Euler's formula puts any common zero of the three partials on the curve.
-/
namespace OMA.S_mo_185349
abbrev P := MvPolynomial (Fin 3) ℚ
def smooth (f : P) := ∀ v : Fin 3 → AlgebraicClosure ℚ, (∀ i, MvPolynomial.aeval v (MvPolynomial.pderiv i f) = 0) → v = 0
def height (v : Fin 3 → ℤ) : ℕ := max (v 0).natAbs (max (v 1).natAbs (v 2).natAbs)
/-- The implied positive constant can be absorbed into the function `b`. -/
theorem main : ∀ (d : ℕ) (f : P), 4 ≤ d → f.IsHomogeneous d → smooth f → (∀ v : Fin 3 → ℚ, MvPolynomial.eval v f = 0 → v = 0) → ∃ b : ℕ → ℝ, Filter.Tendsto b Filter.atTop Filter.atTop ∧ ∀ v : Fin 3 → ℤ, b (height v) ≤ |(MvPolynomial.eval (fun i => (v i : ℚ)) f : ℝ)| := by sorry
end OMA.S_mo_185349
