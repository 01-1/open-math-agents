import Mathlib

/-!
# Rank-one perturbations with the principal minors of an inverse

Source: https://mathoverflow.net/questions/323202/equal-principal-minors-of-matrix-plus-rank-1-and-inverse

Solvability is equivalent to the existence of a matrix in a specified affine
space with all its two-by-two minors zero. The affine equations use the
adjugates of the principal submatrices. Such a matrix factors as an outer
product, including when it is zero. For the requested form A = OG, every
orthogonal O works when G changes exactly one diagonal entry of the identity.
-/

open Matrix

namespace OMA.S_mo_323202

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def principal {n : ℕ} (A : Mat n) (s : Finset (Fin n)) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

def equalMinors {n : ℕ} (B C : Mat n) : Prop :=
  ∀ s : Finset (Fin n), (principal B s).det = (principal C s).det

def cofactorSum {n : ℕ} (A X : Mat n) (s : Finset (Fin n)) : ℝ :=
  ∑ i : s, ∑ j : s, X i.1 j.1 * (principal A s).adjugate j i

def vanishingTwoMinors {n : ℕ} (X : Mat n) : Prop :=
  ∀ i k j l, X i j * X k l = X i l * X k j

def oneScale {n : ℕ} (k : Fin n) (r : ℝ) (i : Fin n) : ℝ :=
  if i = k then r else 1

theorem main :
    (∀ (n : ℕ) (A : Mat n), A.det ≠ 0 →
      ((∃ b c : Fin n → ℝ, equalMinors (A - vecMulVec b c) A⁻¹) ↔
       ∃ X : Mat n, vanishingTwoMinors X ∧
        ∀ s : Finset (Fin n),
          cofactorSum A X s = (principal A s).det - (principal A⁻¹ s).det)) ∧
    (∀ (n : ℕ) (O : Mat n), Oᵀ * O = 1 → ∀ (k : Fin n) (r : ℝ), r ≠ 0 →
      let A := O * diagonal (oneScale k r)
      equalMinors (A - vecMulVec (fun i => (r - r⁻¹) * O i k)
        (fun j => if j = k then 1 else 0)) A⁻¹) := by
  sorry

end OMA.S_mo_323202
