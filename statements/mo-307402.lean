import Mathlib

/-!
# Symmetric coordinates for the equation AXB + (AXB)ᵀ + cX = D

Source: https://mathoverflow.net/questions/307402

There is one unknown per upper-triangular entry. The coefficient matrix comes
from applying the operator to the symmetric coordinate matrices and reading
their upper-triangular entries. For general positive definite A and B, their
separate eigenvalues do not give the proposed uniqueness criterion.
-/

open Matrix

namespace OMA.S_mo_307402

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

def upperIndex {n : ℕ} (i j : Fin n) : Upper n :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

def unpack {n : ℕ} (u : Upper n → ℝ) : Mat n :=
  fun i j => u (upperIndex i j)

def pack {n : ℕ} (X : Mat n) : Upper n → ℝ :=
  fun p => X p.1.1 p.1.2

def applyEquation {n : ℕ} (A B : Mat n) (c : ℝ) (X : Mat n) : Mat n :=
  A * X * B + (A * X * B)ᵀ + c • X

def compressed {n : ℕ} (A B : Mat n) (c : ℝ) : Matrix (Upper n) (Upper n) ℝ :=
  fun p q => pack (applyEquation A B c (unpack (Pi.single q 1))) p

def sampleA : Mat 2 := diagonal ![1, 2]
def sampleB : Mat 2 := !![12, 4; 4, 6]
def sampleX : Mat 2 := diagonal ![2, -1]

theorem main :
    (∀ (n : ℕ) (A B D : Mat n) (c : ℝ), D.IsSymm →
      (∀ u : Upper n → ℝ, (unpack u).IsSymm ∧ pack (unpack u) = u ∧
        (applyEquation A B c (unpack u) = D ↔ (compressed A B c).mulVec u = pack D)) ∧
      (∀ X : Mat n, X.IsSymm → unpack (pack X) = X)) ∧
    (sampleA.PosDef ∧ sampleB.PosDef ∧
      (∀ t : ℝ, (sampleA - t • 1).det = 0 ↔ t = 1 ∨ t = 2) ∧
      (∀ t : ℝ, (sampleB - t • 1).det = 0 ↔ t = 4 ∨ t = 14) ∧
      (∀ i j : Fin 2, (![4, 14] i * ![1, 2] j + ![1, 2] i * ![4, 14] j : ℝ) ≠ 24) ∧
      sampleX.IsSymm ∧ sampleX ≠ 0 ∧ applyEquation sampleA sampleB (-24) sampleX = 0) := by
  sorry

end OMA.S_mo_307402
