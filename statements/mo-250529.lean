import Mathlib

/-! # A question on a paper by Matomaki and Radziwill
Source: https://mathoverflow.net/questions/250529 -/
namespace OMA.S_mo_250529

noncomputable section

def interval (l u : ℝ) : Finset ℕ := Finset.Icc ⌈l⌉₊ ⌊u⌋₊
def primes (P Q : ℝ) := (interval P Q).filter Nat.Prime
def term (a : ℕ → ℂ) (s : ℂ) (n : ℕ) := a n / (n : ℂ) ^ s

theorem main : ∀ (X P Q : ℝ), 1 ≤ X → 2 ≤ P → P ≤ Q → ∀ (a : ℕ → ℂ) (s : ℂ),
    ∑ n ∈ interval X (2*X), term a s n =
      (∑ p ∈ primes P Q, ∑ m ∈ interval (X/p) (2*X/p),
        term a s (p*m) / ((((primes P Q).filter (fun q => q ∣ m)).card : ℂ) + 1)) +
      ∑ n ∈ (interval X (2*X)).filter (fun n => Nat.Coprime n ((primes P Q).prod id)), term a s n := by sorry
end
end OMA.S_mo_250529
