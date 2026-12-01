import Mathlib
/-! # When is a quotient of a power series ring over a field integrally closed?
https://mathoverflow.net/questions/291281

A bounded-denominator criterion involving only congruences modulo the prime ideal.
-/
namespace OMA.S_mo_291281

def Criterion {R : Type*} [CommRing R] (p : Ideal R) : Prop :=
  ∀ a b c : R, b ∉ p → c ∉ p →
    (∀ n : ℕ, ∃ d : R, c * a^n - b^n * d ∈ p) → ∃ d : R, a - b*d ∈ p

theorem main :
    (∀ (n : ℕ) (p : Ideal (MvPowerSeries (Fin n) ℚ)) [p.IsPrime],
      IsIntegrallyClosed (MvPowerSeries (Fin n) ℚ ⧸ p) ↔ Criterion p) ∧
    (∀ (R : Type*) [CommRing R] [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime],
      IsIntegrallyClosed (R ⧸ p) ↔ Criterion p) := by sorry
end OMA.S_mo_291281