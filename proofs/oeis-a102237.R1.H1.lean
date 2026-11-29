import OMAReductions.R_oeis_a102237_R1

/-!
# oeis-a102237.R1.H1

For each `n` with `5 < n ≤ 20` we exhibit an explicit set of `n` distinct primes whose
sum is `2 ^ n`. For even `n` the set consists of small odd primes together with one large
prime; for odd `n` it also contains `2`. The large prime is `2 ^ n` minus the sum of the
small ones, and its primality is checked by `norm_num`.
-/

namespace OMAProof.A102237H1

/-- Packaging of an explicit witness. -/
theorem witness (n : ℕ) (S : Finset ℕ) (h1 : S.card = n) (h2 : ∀ p ∈ S, p.Prime)
    (h3 : ∑ p ∈ S, p = 2 ^ n) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n :=
  ⟨S, h1, h2, h3⟩

end OMAProof.A102237H1

open OMAProof.A102237H1 in
theorem OMA.solution : OMA.R_oeis_a102237_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact witness 6 {3, 5, 7, 13, 17, 19} (by decide) (by norm_num) (by decide)
  · exact witness 7 {2, 3, 5, 7, 11, 17, 83} (by decide) (by norm_num) (by decide)
  · exact witness 8 {3, 5, 7, 11, 13, 17, 19, 181} (by decide) (by norm_num) (by decide)
  · exact witness 9 {2, 3, 5, 7, 11, 13, 17, 23, 431} (by decide) (by norm_num) (by decide)
  · exact witness 10 {3, 5, 7, 11, 13, 17, 19, 23, 43, 883} (by decide) (by norm_num)
      (by decide)
  · exact witness 11 {2, 3, 5, 7, 11, 13, 17, 19, 23, 41, 1907} (by decide) (by norm_num)
      (by decide)
  · exact witness 12 {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 61, 3877} (by decide)
      (by norm_num) (by decide)
  · exact witness 13 {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 83, 7949} (by decide)
      (by norm_num) (by decide)
  · exact witness 14 {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 61, 16087} (by decide)
      (by norm_num) (by decide)
  · exact witness 15 {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 89, 32441} (by decide)
      (by norm_num) (by decide)
  · exact witness 16 {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 109, 65101}
      (by decide) (by norm_num) (by decide)
  · exact witness 17 {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 101, 130643}
      (by decide) (by norm_num) (by decide)
  · exact witness 18
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 113, 261593}
      (by decide) (by norm_num) (by decide)
  · exact witness 19
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 71, 523777}
      (by decide) (by norm_num) (by decide)
  · exact witness 20
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 127, 1047883}
      (by decide) (by norm_num) (by decide)
