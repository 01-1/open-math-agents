import Mathlib
/-! # Minkowski isometries
https://mathoverflow.net/questions/314403

We use the signed squared interval (equivalently the interval with complex square root), retaining the sign for timelike displacements. There are `n` spatial coordinates and one time coordinate.
-/
namespace OMA.S_mo_314403
abbrev V (n : ℕ) := Fin (n+1) → ℝ
def w (n : ℕ) (c : ℝ) (i : Fin (n+1)) : ℝ := if i = Fin.last n then -(c^2) else 1
def B {n : ℕ} (c : ℝ) (x y : V n) : ℝ := ∑ i, w n c i * x i * y i
theorem main : ∀ (n : ℕ) (c : ℝ), 0 < c → ∀ f : V n → V n,
    (∀ x y, B c (f x - f y) (f x - f y) = B c (x-y) (x-y)) →
    ∃! p : V n × (V n →ₗ[ℝ] V n), (∀ x, f x = p.1 + p.2 x) ∧
      ∀ x y, B c (p.2 x) (p.2 y) = B c x y := by sorry
end OMA.S_mo_314403
