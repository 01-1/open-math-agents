import Mathlib

/-!
# A108315: composite n with a prime prime-power sum

Source: https://oeis.org/A108315
Credit: @trnorga

The entry lists the composite numbers n for which the following number is prime: write
n = p_1 * p_2 * ... * p_k as a product of primes with multiplicity (so k counts the prime factors
with multiplicity), and add the k numbers p_i ^ k. For example 26 = 2 * 13 gives 2^2 + 13^2 = 173,
which is prime, so 26 is a term; 45 = 3 * 3 * 5 gives 3^3 + 3^3 + 5^3 = 179, which is prime.

The entry's own number is truncated in the database (it ends at the words and v is the number), so
the arithmetic is taken from the program in the entry (Harvey P. Dale, Jul 21 2018):
`CompositeQ[n] && PrimeQ[Total[fi ^ PrimeOmega[n]]]`, where `fi` is the list of prime factors of n
with multiplicity and `PrimeOmega` counts them with multiplicity. That is exactly the definition
below, and it reproduces the entry's data: the terms up to 600 are the ones this file computes, and
the 56 terms of the b-file are their initial segment.

The entry's comment: some consecutive terms are (74, 75), (152, 153), (325, 326), ... and it
conjectures that there are infinitely many consecutive values, i.e. infinitely many n such that n
and n + 1 are both terms. That is `main`. For a subset of the naturals, being infinite is the same
as being unbounded, so `main` also says: for every bound N there is a pair (n, n + 1) of terms with
n > N.
-/

namespace OMA.S_oeis_a108315

/-- `bigOmega n`: the number of prime factors of `n`, counted with multiplicity (this is the
exponent `v` of the entry). -/
abbrev bigOmega (n : ℕ) : ℕ := ∑ p ∈ n.factorization.support, n.factorization p

/-- The prime factors of `n` with multiplicity, each raised to the number of prime factors, summed:
the number whose primality decides membership in the sequence. -/
abbrev primePowerSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support, n.factorization p * p ^ bigOmega n

/-- `n` is a term of the sequence: composite, and its prime-power sum is prime. -/
abbrev IsTerm (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime ∧ (primePowerSum n).Prime

/-- Conjecture (in the entry's comment): there are infinitely many consecutive values, that is,
infinitely many `n` such that both `n` and `n + 1` are terms of the sequence. -/
theorem main : {n : ℕ | IsTerm n ∧ IsTerm (n + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a108315
