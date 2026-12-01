import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.RingTheory.Ideal.Span

/-!
# Integral Bruhat factorisations
Source: https://mathoverflow.net/questions/498193

For every dimension and every principal ideal domain, we classify the invertible
matrices that are products of an invertible upper triangular matrix, a permutation
matrix, and an invertible upper triangular matrix.

For each candidate permutation, reorder the columns so that each proposed pivot
lies on the diagonal. At column `j`, keep the principal submatrix on the pivot
rows whose original column indices are at most that of `j`, padding it with an
identity matrix on the complement. Require its determinant to be a unit.
Its inverse gives the unique linear combination of the selected columns whose
entries at the selected rows form the coordinate vector at `j`. Require this
combination to vanish strictly below row `j`. These tests use only the input
matrix and a candidate permutation. The algorithm question in the source is
conditional on the absence of a classification.
-/

namespace OMA.S_mo_498193

open Matrix

/-- Projection onto the pivot rows selected through the column with pivot `j`. -/
def pivotProjection {R : Type*} [Ring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (j : Fin n) : Matrix (Fin n) (Fin n) R :=
  diagonal (fun i ↦ if σ i ≤ σ j then 1 else 0)

/-- Put the selected principal submatrix on its original indices and the identity on the rest. -/
def paddedCorner {R : Type*} [Ring R] {n : ℕ}
    (E A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  E * A * E + (1 - E)

/-- A finite test for a specified permutation, using unit determinants and entry equalities. -/
noncomputable def passesPivotTest {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) : Prop :=
  let N := M.submatrix id σ
  ∀ j : Fin n,
    let E := pivotProjection (R := R) σ j
    let C := paddedCorner E N
    IsUnit C.det ∧ ∀ i : Fin n, j < i → (N * E * C⁻¹) i j = 0

/-- Integral Bruhat factorisability is exactly the existence of a permutation passing the test. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) (M : Matrix (Fin n) (Fin n) R) (_ : IsUnit M),
    (∃ (U V : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)),
      IsUnit U ∧ IsUnit V ∧ U.IsUpperTriangular ∧ V.IsUpperTriangular ∧
        M = U * (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * V) ↔
    ∃ σ : Equiv.Perm (Fin n), passesPivotTest M σ := by sorry

end OMA.S_mo_498193
