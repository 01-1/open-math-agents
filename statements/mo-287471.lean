import Mathlib
/-! # Diagonalization of Hermitian Matrix Polynomials
https://mathoverflow.net/questions/287471

Is pointwise inertia domination sufficient for factorization with the prescribed diagonal?
-/
namespace OMA.S_mo_287471
open Matrix Polynomial
noncomputable section
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) (Polynomial ℂ)
def atReal {n} (A : M n) (x : ℝ) := A.map (Polynomial.eval (x : ℂ))
def adj {n} (U : M n) : M n := fun i j => (U j i).map (starRingEnd ℂ)
def pos {n} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) : ℕ := by
  classical exact (Finset.univ.filter fun i => 0 < h.eigenvalues i).card
def neg {n} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) : ℕ := by
  classical exact (Finset.univ.filter fun i => h.eigenvalues i < 0).card
theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : M n) (d : Fin n → Polynomial ℂ)
    (hA : ∀ x, (atReal A x).IsHermitian) (hD : ∀ x, (atReal (diagonal d) x).IsHermitian),
    (∀ x, pos (hA x) ≤ pos (hD x) ∧ neg (hA x) ≤ neg (hD x)) →
    ∃ U : M n, A = U * diagonal d * adj U := by sorry
end
end OMA.S_mo_287471
