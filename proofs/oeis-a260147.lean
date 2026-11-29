import OMAStatements.S_oeis_a260147
import Mathlib

/-!
# A260147 at powers of two and at primes

Both conjectured values follow from the divisor sum that defines `a`.

* For a prime `p > 3` the divisors are `1` and `p`. The divisor `1` contributes
  `C(2, p - 1) + (-1)^(p + 1) * C(p, 1) = 0 + p`, and the divisor `p` contributes
  `C(2p, 0) + C(1, 2p - 1) = 1 + 0`.
* For `m = 2^n` with `n > 0` the divisors are `2^j`, `j = 0, ..., n`. The divisor `2^n`
  contributes `1`. For `j < n` the quotient `2^(n - j)` is even, so the divisor `2^j`
  contributes `g j - g (n - 1 - j)` with `g j = C(2^(j + 1), 2^(n - j) - 1)`, and these
  cancel in pairs when summed over `j < n`.
-/

open OMA.S_oeis_a260147 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260147.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have h2 : (2 : ℕ) ^ n ≠ 0 := by positivity
    have hlast : ((Nat.choose (2 * 2 ^ n) (2 ^ n / 2 ^ n - 1) : ℤ)
        + (-1) ^ (2 ^ n / 2 ^ n + 1) * (Nat.choose (2 ^ n / 2 ^ n) (2 * 2 ^ n - 1) : ℤ)) = 1 := by
      have h1 : 2 ^ n / 2 ^ n = 1 := Nat.div_self (by positivity)
      have hge : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have h3 : 1 < 2 * 2 ^ n - 1 := by omega
      rw [h1, Nat.choose_eq_zero_of_lt h3]
      simp
    have key : ∀ j ∈ Finset.range n,
        ((Nat.choose (2 * 2 ^ j) (2 ^ n / 2 ^ j - 1) : ℤ)
          + (-1) ^ (2 ^ n / 2 ^ j + 1) * (Nat.choose (2 ^ n / 2 ^ j) (2 * 2 ^ j - 1) : ℤ))
        = (Nat.choose (2 ^ (j + 1)) (2 ^ (n - j) - 1) : ℤ)
          - (Nat.choose (2 ^ (n - 1 - j + 1)) (2 ^ (n - (n - 1 - j)) - 1) : ℤ) := by
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hdiv : 2 ^ n / 2 ^ j = 2 ^ (n - j) := Nat.pow_div hj'.le (by norm_num)
      have he : Even (2 ^ (n - j)) := (Nat.even_pow).mpr ⟨even_two, by omega⟩
      have hodd : (-1 : ℤ) ^ (2 ^ (n - j) + 1) = -1 := by
        rw [pow_succ, he.neg_one_pow]
        ring
      have e1 : n - 1 - j + 1 = n - j := by omega
      have e2 : n - (n - 1 - j) = j + 1 := by omega
      have e3 : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
      rw [hdiv, hodd, e1, e2, e3]
      ring
    have hr := Finset.sum_range_reflect
      (fun i => ((Nat.choose (2 ^ (i + 1)) (2 ^ (n - i) - 1) : ℕ) : ℤ)) n
    beta_reduce at hr
    have hrest : ∑ j ∈ Finset.range n, ((Nat.choose (2 * 2 ^ j) (2 ^ n / 2 ^ j - 1) : ℤ)
        + (-1) ^ (2 ^ n / 2 ^ j + 1) * (Nat.choose (2 ^ n / 2 ^ j) (2 * 2 ^ j - 1) : ℤ)) = 0 := by
      rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, hr, sub_self]
    unfold a
    rw [if_neg h2, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ, hrest, hlast, zero_add]
  · intro p hp h3
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hev : Even (p + 1) := hodd.add_one
    have c1 : Nat.choose (2 * 1) (p / 1 - 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by rw [Nat.div_one]; omega)
    have c2 : Nat.choose (p / p) (2 * p - 1) = 0 := by
      rw [Nat.div_self hp.pos]
      exact Nat.choose_eq_zero_of_lt (by omega)
    unfold a
    rw [if_neg hp.ne_zero, hp.divisors, Finset.sum_pair hp.one_lt.ne, c1, c2, Nat.div_one,
      Nat.div_self hp.pos, hev.neg_one_pow]
    simp
