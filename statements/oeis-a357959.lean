import Mathlib

namespace OMA.S_oeis_a357959

/-- Apéry's numbers for ζ(3), A005259. -/
def W (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k)^2 * ((n+k).choose k)^2

/-- Apéry's numbers for ζ(2), A005258. -/
def Z (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k)^2 * (n+k).choose k

/-- Peter Bala's prime-index conjecture 1 and the prime-index assertion of his
product conjecture 3 on A357959. -/
def Statement : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  (5 * W (p-1) + 2 * Z p ≡ 11 [MOD p^5]) ∧
  (W (p-1)^5 * Z p^6 ≡ 3^6 [MOD p^5])

theorem main : Statement := by sorry

end OMA.S_oeis_a357959
