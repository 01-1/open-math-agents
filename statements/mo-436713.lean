import Mathlib

/-! # When does a multiplicative subset of matrices have positive trace?
Source: https://mathoverflow.net/questions/436713

A sufficient condition: in a common basis the generators are block upper triangular,
with entrywise nonnegative diagonal blocks. The blocks strictly above the diagonal
are unrestricted. -/
namespace OMA.S_mo_436713

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Good {n : ℕ} (b : Fin n → ℕ) (M : Mat n) : Prop :=
  M.BlockTriangular b ∧ ∀ i j, b i = b j → 0 ≤ M i j

theorem main : ∀ (n m : ℕ) [NeZero n] [NeZero m] (A : Fin m → Mat n),
    (∃ (P : (Mat n)ˣ) (b : Fin n → ℕ), ∀ s, Good b (↑P * A s * ↑P⁻¹)) →
    ∀ w : List (Fin m), 0 ≤ ((w.map A).prod).trace := by sorry

end OMA.S_mo_436713
