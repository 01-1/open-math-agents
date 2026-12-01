import Mathlib
/-! # Find logarithm of a matrix containing a constrained set of basis elements
https://mathoverflow.net/questions/282840

Spectral feasibility criterion (including a singleton family): in some unitary eigenbasis of U the real linear combination must be diagonal, with diagonal entries lifting the corresponding eigenphases. The eigenbasis is allowed to vary inside repeated eigenspaces.
-/
namespace OMA.S_mo_282840
open Matrix
open scoped Matrix
theorem main : ∀ {n N : ℕ}, 0 < n → 0 < N → ∀ (U : Matrix (Fin n) (Fin n) ℂ), U ∈ Matrix.unitaryGroup (Fin n) ℂ → ∀ (g : Fin N → Matrix (Fin n) (Fin n) ℂ), (∀ k, (g k).IsHermitian) →
 ((∃ c : Fin N → ℝ, NormedSpace.exp (Complex.I • (∑ k, c k • g k)) = U) ↔
 ∃ (V : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ) (c : Fin N → ℝ),
 U = V.val * diagonal (fun j => Complex.exp (Complex.I * a j)) * V.valᴴ ∧
 ∑ k, c k • g k = V.val * diagonal (fun j => (a j : ℂ)) * V.valᴴ) := by sorry
end OMA.S_mo_282840
