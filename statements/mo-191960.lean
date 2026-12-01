import Mathlib

/-! Effects of merging states on the limiting distribution of a Markov Chain.
https://mathoverflow.net/questions/191960 -/
namespace OMA.S_mo_191960
open Filter Topology BigOperators

def stochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def redirect {n : ℕ} (q s : Fin n) (i : Fin n) : Fin n := if i = q then s else i

/-- Represent the merged chain on the original index set by giving the deleted
state a zero incoming column. Its outgoing row is immaterial; here it is a
copy of the survivor's row. Initial states are redirected as well. -/
def merge {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q s : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k, if redirect q s k = j then P (redirect q s i) k else 0

def HasLimit {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (μ : Fin n → ℝ) : Prop :=
  ∀ j, Tendsto (fun t : ℕ => (P ^ t) i j) atTop (𝓝 (μ j))

def cost {n : ℕ} (w : Fin n → ℕ) (μ : Fin n → ℝ) : ℝ := ∑ j, μ j * (w j : ℝ)

theorem main : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℕ)
    (i q s : Fin n), q ≠ s → stochastic P →
    ∀ μ μq μs : Fin n → ℝ,
    HasLimit P i μ →
    HasLimit (merge P q s) (redirect q s i) μq →
    HasLimit (merge P s q) (redirect s q i) μs →
    cost w μq ≤ cost w μ ∨ cost w μs ≤ cost w μ := by sorry
end OMA.S_mo_191960
