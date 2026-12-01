import Mathlib
/-! # Vector fields on quasi-spheres
Source: https://mathoverflow.net/questions/293742 -/
namespace OMA.S_mo_293742
abbrev Ambient (p q : ℕ) := (Fin p → ℝ) × (Fin q → ℝ)
def form {p q : ℕ} (x y : Ambient p q) : ℝ := (∑ i, x.1 i * y.1 i) - ∑ j, x.2 j * y.2 j
abbrev Sphere (p q : ℕ) := {x : Ambient p q // form x x = 1}
def rho (n : ℕ) := 8 * (n.factorization 2 / 4) + 2 ^ (n.factorization 2 % 4)
/-- On the regular unit level, tangency means orthogonality to the radius for `form`. -/
theorem main : ∀ (p q : ℕ), 0 < p → 0 < q → ¬ ∃ V : Fin (rho (p+q)) → Sphere p q → Ambient p q, (∀ i, Continuous (V i)) ∧ (∀ i x, form x.val (V i x) = 0) ∧ ∀ x, LinearIndependent ℝ (fun i => V i x) := by sorry
end OMA.S_mo_293742
