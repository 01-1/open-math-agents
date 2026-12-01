import Mathlib
/-! # Showing the positivity of p-adic density of zeroes of a polynomial
https://mathoverflow.net/questions/227342 -/
namespace OMA.S_mo_227342
open MvPolynomial Filter
noncomputable def count (n p t : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) : ℕ :=
  Nat.card {x : Fin n → (ZMod (p^t))ˣ // eval₂ (Int.castRingHom _) (fun i => (x i : ZMod (p^t))) f = 0}
noncomputable def ratio (n p : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) (t : ℕ) : ℝ :=
  (p:ℝ)^t * count n p t f / (Nat.totient (p^t):ℝ)^n
theorem main : ∀ (n p : ℕ) [Fact p.Prime], 0 < n → ∀ f : MvPolynomial (Fin n) ℤ,
  (∃ x : Fin n → (PadicInt p)ˣ, eval₂ (Int.castRingHom _) (fun i => (x i : PadicInt p)) f = 0 ∧
    ∃ i, eval₂ (Int.castRingHom _) (fun j => (x j : PadicInt p)) (pderiv i f) ≠ 0) →
  ∃ μ : ℝ, 0 < μ ∧ Tendsto (ratio n p f) atTop (nhds μ) := by sorry
end OMA.S_mo_227342
