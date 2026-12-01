import Mathlib
/-! # Eigenvalues of a sum of Hermitian positive definite circulant matrix and a positive diagonal matrix
Source: https://mathoverflow.net/questions/98434 -/
namespace OMA.S_mo_98434
open Matrix
/-- The unnormalized Fourier eigenvector matrix, depending only on the size. -/
noncomputable def F (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vandermonde (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I / n) ^ i.val)
/-- With `l` the eigenvalues indexed by Fourier mode, this determinant pencil uses only `l` and the ordered diagonal `d`. -/
theorem main : ∀ (n : ℕ), [NeZero n] → ∀ (a d l : Fin n → ℝ),
    (Matrix.circulant a).PosDef → (∀ i, 0 < d i) →
    (Matrix.circulant a).map ((↑) : ℝ → ℂ) * F n =
      F n * diagonal (fun i => (l i : ℂ)) →
    ∀ x : ℂ, x ∈ spectrum ℂ ((Matrix.circulant a).map ((↑) : ℝ → ℂ) +
      diagonal (fun i => (d i : ℂ))) ↔
      (Matrix.of (fun i j => (x - d i - l j) * F n i j)).det = 0 := by sorry
end OMA.S_mo_98434
