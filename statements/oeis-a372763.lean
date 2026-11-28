import Mathlib

/-!
# A372763: Denominator of the continued fraction 1/(2-3/(3-4/(4-5/(...(n-1)-n/(n+5))))).

Source: https://oeis.org/A372763 (OEIS Foundation, CC BY-SA 4.0).

Entry A372763, offset 3. Data
13, 19, 5, 31, 37, 43, 7, 11, 61, 67, 73, 79, 17, 1, 97, 103, 109, 23, 11, 127, 1, 139, 29, ...

Comments of the entry (the catalogued conjecture):
Conjecture 1: The sequence contains only 1's and the primes.
Conjecture 2: Except for 2 and 3, all primes appear in the sequence once.
Conjecture: Record values correspond to A045375(m), m > 2. - Bill McEachen, Aug 03 2024

Formalization notes.
* `nest j y` is the expression 2 - 3/(3 - 4/(... ((j+1) - (j+2)/y))) with j levels, as a
  rational number: one more level replaces the innermost y by (j+2) - (j+3)/y. The continued
  fraction of the entry is 1 / nest (n-2) (n+5); for n = 3 this is 1/(2 - 3/8) = 8/13.
* `a n` is the denominator (`Rat.den`, the positive denominator in lowest terms). The values
  a(3), ..., a(39) agree with the data.
* No division by zero occurs in the continued fraction: the inner values
  k - (k+1)/(...) are at least k - 2 for k >= 3. Thus the division of ℚ in Lean (with x/0 = 0)
  gives the true value.
* Conjecture 1 is read as: a(n) is 1 or a prime for every n >= 3.
* Conjecture 2 is read literally: every prime other than 2 and 3 occurs exactly once among
  the terms a(n), n >= 3 (the claim says nothing about 2 and 3).
* The record values are the terms a(n), n >= 3, larger than every earlier term a(m),
  3 <= m < n. A045375 is the sequence of primes congruent to 1 or 2 mod 6 (offset 1:
  2, 7, 13, 19, 31, ...), written `A045375 m` with m >= 1. Both the record values and the
  terms A045375(m), m > 2, are strictly increasing, so correspond is read as: the set of record
  values equals the set of terms A045375(m) with m > 2.
* `main` is the conjunction of the three conjectures.
-/

namespace OMA.S_oeis_a372763

/-- `nest j y` is the expression 2 - 3/(3 - 4/(4 - ... ((j+1) - (j+2)/y))) with `j` levels:
`nest 0 y = y`, `nest 1 y = 2 - 3/y`, `nest 2 y = 2 - 3/(3 - 4/y)`, and so on. -/
def nest : ℕ → ℚ → ℚ
  | 0, y => y
  | j + 1, y => nest j ((j + 2 : ℚ) - (j + 3 : ℚ) / y)

/-- A372763(n), n ≥ 3: the denominator of 1/(2 - 3/(3 - 4/(4 - ... ((n-1) - n/(n+5))))). -/
def a (n : ℕ) : ℕ := (1 / nest (n - 2) ((n : ℚ) + 5)).den

/-- A045375(m), m ≥ 1: the m-th prime congruent to 1 or 2 mod 6 (2, 7, 13, 19, 31, ...). -/
noncomputable def A045375 (m : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ (p % 6 = 1 ∨ p % 6 = 2)) (m - 1)

/-- `v` is a record value of the sequence: `v = a n` for some `n ≥ 3` with `a m < a n` for
every `3 ≤ m < n`. -/
def IsRecordValue (v : ℕ) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ a n = v ∧ ∀ m : ℕ, 3 ≤ m → m < n → a m < a n

/-- Conjecture 1, Conjecture 2 and the record-value conjecture of the entry. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → a n = 1 ∨ (a n).Prime) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∃! n : ℕ, 3 ≤ n ∧ a n = p) ∧
    (∀ v : ℕ, IsRecordValue v ↔ ∃ m : ℕ, 2 < m ∧ A045375 m = v) := by
  sorry

end OMA.S_oeis_a372763
