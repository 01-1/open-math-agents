import Mathlib

/-!
# MO 144782: characteristic polynomials of the tridiagonal matrix diag(1..n) + b (off-diagonal), n = 2, 3

Source: https://mathoverflow.net/questions/144782
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for eigenvalues and eigenvectors of the n x n symmetric tridiagonal matrix with
diagonal 1, 2, ..., n and constant off-diagonal entry b. This file formalizes only the special
cases n = 2 and n = 3, giving the characteristic polynomials explicitly (over the reals, as
polynomials in X, with C b the constant polynomial b):
n = 2: X^2 - 3 X + (2 - b^2);  n = 3: (X-1)(X-2)(X-3) - b^2 (X-1) - b^2 (X-3).
-/

namespace OMA.S_mo_144782

open Polynomial

theorem main : ∀ b : ℝ,
    (Matrix.of ![![(1 : ℝ), b], ![b, 2]]).charpoly = X ^ 2 - 3 * X + (2 - C b ^ 2) ∧
    (Matrix.of ![![(1 : ℝ), b, 0], ![b, 2, b], ![0, b, 3]]).charpoly =
      (X - 1) * (X - 2) * (X - 3) - C b ^ 2 * (X - 1) - C b ^ 2 * (X - 3) := by sorry

end OMA.S_mo_144782
