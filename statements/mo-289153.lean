import Mathlib

/-! # A new proof of a square matrix is similar to its transpose (not completed)
https://mathoverflow.net/questions/289153

The subsequence step in the proposed density argument: for a diagonalizable approximation to a nondiagonalizable matrix, can the conjugators be chosen with an invertible subsequential limit? We write the similarity relation without inverses as `A * P = P * A.transpose`.
-/
namespace OMA.S_mo_289153
open Filter Topology
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def Diagable {n : ℕ} (A : Mat n) : Prop := ∃ (S : Mat n) (d : Fin n → ℂ), S.det ≠ 0 ∧ A * S = S * Matrix.diagonal d

theorem main : ∀ (n : ℕ), 0 < n → ∀ (M : Mat n) (A : ℕ → Mat n), ¬ Diagable M → (∀ k, Diagable (A k)) → Tendsto A atTop (𝓝 M) → ∃ (P : ℕ → Mat n) (φ : ℕ → ℕ) (Q : Mat n), (∀ k, (P k).det ≠ 0 ∧ A k * P k = P k * (A k).transpose) ∧ StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) ∧ Q.det ≠ 0 := by sorry
end OMA.S_mo_289153
