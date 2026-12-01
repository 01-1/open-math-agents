import Mathlib

/-! # An inequality of KL divergence for two different distributions passing through a same channel
https://mathoverflow.net/questions/370686

Discrete formulation. We use conditional relative entropy, i.e. the row KL
is averaged under the law of the conditioning variable (mutual information).
The two auxiliary channels can be sampled independently given the input:
only their marginal output laws enter the random selection.
-/
namespace OMA.S_mo_370686
noncomputable section

def Law {n : ℕ} (p : Fin n → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def output {n m : ℕ} (p : Fin n → ℝ) (K : Fin n → Fin m → ℝ) (y : Fin m) : ℝ :=
  ∑ x, p x * K x y

def selected {n : ℕ} (p : Fin n → ℝ) (A B : Fin n → Fin n → ℝ) (t : ℝ) (z : Fin n) : ℝ :=
  t * output p A z + (1-t) * output p B z

/-- If a joint mass is positive, the output marginal there is positive too;
zero-mass terms contribute zero. -/
def condKL {n m : ℕ} (p : Fin n → ℝ) (K : Fin n → Fin m → ℝ) : ℝ :=
  ∑ x, p x * ∑ y, K x y * Real.log (K x y / output p K y)

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (p : Fin n → ℝ)
    (A B : Fin n → Fin n → ℝ) (K : Fin n → Fin m → ℝ),
    Law p → (∀ x, Law (A x)) → (∀ x, Law (B x)) → (∀ x, Law (K x)) →
    ∃ t ∈ Set.Icc (0:ℝ) 1, condKL (selected p A B t) K ≤ condKL p K := by sorry
end
end OMA.S_mo_370686
