import Mathlib

/-! # Asymptotic mixing time and Euclidean probability distance for path graphs
https://mathoverflow.net/questions/481790 -/
namespace OMA.S_mo_481790
noncomputable section

-- The path has n+2 vertices. At an endpoint both choices take the unique edge.
abbrev V (n : ℕ) := Fin (n+2)
def left {n} (i : V n) : V n := ⟨if i.val = 0 then 1 else i.val-1, by split <;> omega⟩
def right {n} (i : V n) : V n := ⟨if i.val = n+1 then n else i.val+1, by split <;> omega⟩
-- P^t applied to an observable f.
def walk {n} (f : V n → ℝ) : ℕ → V n → ℝ
  | 0, i => f i
  | t+1, i => (walk f t (left i) + walk f t (right i))/2

def law {n} (μ : V n → ℝ) := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1
def expect {n} (μ : V n → ℝ) (t : ℕ) (f : V n → ℝ) := ∑ i, μ i * walk f t i
-- Stationarity weights vertices by degree: choose an edge uniformly and then either end.
def stat (n : ℕ) (f : V n → ℝ) : ℝ := (∑ j : Fin (n+1), (f j.castSucc + f j.succ)) / (2 * ((n:ℝ)+1))
def ind {n} (s : Finset (V n)) (i : V n) : ℝ := if i ∈ s then 1 else 0

def euGood (n t : ℕ) (ε : ℝ) := ∀ μ, law μ → Real.sqrt (∑ i : V n, (expect μ t (ind {i}) - stat n (ind {i}))^2) < ε
-- Total variation is the maximum discrepancy in event probabilities.
def tvGood (n t : ℕ) (ε : ℝ) := ∀ μ, law μ → ∀ s : Finset (V n), |expect μ t (ind s) - stat n (ind s)| ≤ ε

def rate (good : ℕ → ℕ → ℝ → Prop) := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ N : ℕ, ∀ n ≥ N, ∃ t : ℕ, IsLeast {k | good n k ε} t ∧ c * ((n:ℝ)+2)^2 * Real.log (1/ε) ≤ t ∧ (t:ℝ) ≤ C * ((n:ℝ)+2)^2 * Real.log (1/ε)

theorem main : rate euGood ∧ rate tvGood := by sorry
end
end OMA.S_mo_481790
