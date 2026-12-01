import Mathlib
/-! # Generalizing Autonne-Takagi factorization
https://mathoverflow.net/questions/302741

Starting from an ordinary Takagi factorization (whose existence for each A is the classical theorem in the question), rephase its diagonalizer. The embedded subgroup is represented as scalar (nk)-th roots times special unitary matrices. -/
namespace OMA.S_mo_302741
open Matrix
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def restricted (n k : ℕ) (W : M n) : Prop := ∃ (r : ℂ) (S : M n), r^(n*k) = 1 ∧ S ∈ unitaryGroup _ ℂ ∧ S.det = 1 ∧ W = r • S
theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∀ (A U : M n) (d : Fin n → ℝ), A.IsSymm → A.det ≠ 0 → (∀ i, 0 ≤ d i) → U ∈ unitaryGroup _ ℂ → U*A*U.transpose = diagonal (fun i => (d i : ℂ)) →
 (∃ (t : ℂ), ‖t‖ = 1 ∧ ∀ r : ℂ, r^(n*k) = 1 → restricted n k ((r*t) • U) ∧ ((r*t) • U)*A*((r*t) • U).transpose = (r*t)^2 • diagonal (fun i => (d i : ℂ))) ∧
 (∀ (W : M n) (z : ℂ), restricted n k W → W*A*W.transpose = z • diagonal (fun i => (d i : ℂ)) → (z^n * ∏ i, (d i : ℂ))^k = A.det^k) := by sorry
end OMA.S_mo_302741
