import Mathlib
/-! # When do two lattices have the same stabilizer in the diagonal torus?
https://mathoverflow.net/questions/196474
-/
namespace OMA.S_mo_196474
abbrev V (p n : ℕ) [Fact p.Prime] := Fin n → ℚ_[p]
/-- Ball-sandwich characterization of full lattices in finite-dimensional p-adic space. -/
def Full {p n : ℕ} [Fact p.Prime] (L : Submodule ℤ_[p] (V p n)) := ∃ r R : ℝ, 0 < r ∧ (∀ x, (∀ i, ‖x i‖ ≤ r) → x ∈ L) ∧ ∀ x ∈ L, ∀ i, ‖x i‖ ≤ R
def Carries {p n : ℕ} [Fact p.Prime] (t : Fin n → ℚ_[p]ˣ) (L M : Submodule ℤ_[p] (V p n)) := ∀ x, x ∈ L ↔ (fun i => (t i : ℚ_[p]) * x i) ∈ M
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 2 < p → 0 < n → ∀ L M : Submodule ℤ_[p] (V p n), Full L → Full M → (∀ t, Carries t L L ↔ Carries t M M) → ∃ t, Carries t L M := by sorry
end OMA.S_mo_196474
