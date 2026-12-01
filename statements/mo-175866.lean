import Mathlib

/-! # Cholesky decomposition of a large covariance matrix
https://mathoverflow.net/questions/175866
-/
namespace OMA.S_mo_175866

noncomputable def mean {D n : ℕ} (P : Matrix (Fin D) (Fin n) ℝ) (i : Fin D) : ℝ := (∑ k, P i k) / n

noncomputable def cov {D n : ℕ} (P : Matrix (Fin D) (Fin n) ℝ) (i j : Fin D) : ℝ :=
  (∑ k, (P i k - mean P i) * (P j k - mean P j)) / ((n : ℝ) - 1)

theorem main : ∀ (D n : ℕ), 0 < D → 2 ≤ n → ∀ P : Matrix (Fin D) (Fin n) ℝ,
    ∃ L : Fin D → ℝ, ∀ i j, cov P i j = L i * L j := by sorry

end OMA.S_mo_175866
