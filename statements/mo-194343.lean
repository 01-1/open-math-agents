import Mathlib
/-! # Prime factors of sums of powers of a primitive root
https://mathoverflow.net/questions/194343

Enumerate the rational primes by factoring absolute integral norms, without factoring ideals.
-/
namespace OMA.S_mo_194343
open NumberField
noncomputable def subsetSum {p : ℕ} [NeZero p] {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p) (s : Finset (Fin (p-1))) : 𝓞 (CyclotomicField p ℚ) := ∑ i ∈ s, hζ.toInteger ^ (i : ℕ)
theorem main : ∀ (p : ℕ) [Fact p.Prime] [NeZero p], 3 < p → ∀ {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p) (q : ℕ), q.Prime → ((∃ (s : Finset (Fin (p-1))) (P : Ideal (𝓞 (CyclotomicField p ℚ))), subsetSum hζ s ≠ 0 ∧ P.IsPrime ∧ P.under ℤ = Ideal.span {(q : ℤ)} ∧ subsetSum hζ s ∈ P) ↔ ∃ s : Finset (Fin (p-1)), q ∈ ((Algebra.norm ℤ (subsetSum hζ s)).natAbs).primeFactors) := by sorry
end OMA.S_mo_194343
