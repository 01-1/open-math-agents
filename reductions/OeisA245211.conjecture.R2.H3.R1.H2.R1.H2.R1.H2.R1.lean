import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1

/-!
# Separate the counts below 99 from the remaining large counts

Below 99 the odd counts that are at least 75 and not prime powers are
75, 77, 85, 87, 91, 93 and 95 (79, 83, 89 and 97 are prime and 81 = 3^4).
H1 covers these counts except 77, without the residue hypothesis on the
prime factors of 2^r+1; H2 is the 77-factor case, which needs a much larger
position search; H3 is the parent hypothesis for the counts from 99 on.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-- No squarefree fixed point with an odd, non-prime-power count in [75, 99) other than 77. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 75 ≤ n.primeFactors.card → n.primeFactors.card < 99 →
    n.primeFactors.card ≠ 77 → Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    OeisA245211.a n ≠ n

/-- The squarefree 77-factor case has no fixed point. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 77 →
    OeisA245211.a n ≠ n

/-- The remaining counts are at least 99. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hs h75 hodd hnp hex
  by_cases h77 : n.primeFactors.card = 77
  · exact h2 n hs h77
  · by_cases h99 : n.primeFactors.card < 99
    · exact h1 n hs h75 h99 h77 hodd hnp
    · exact h3 n hs (by omega) hodd hnp hex

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
