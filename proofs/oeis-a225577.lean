import OMAStatements.S_oeis_a225577
import Mathlib

/-!
# OEIS A225577: disproof of the conjectured Mersenne-prime description

Counterexample `n = 2^30 = 1073741824`.

* `2^59 - 1 = 179951 * 3203431780337` and `q = 3203431780337` is prime (Lucas certificate with
  base `3`, `q - 1 = 2^4 * 59 * 421 * 8060489`). If `j^2 = k^2` modulo `2^59 - 1` with
  `0 < j < k <= 2^30`, then `q` divides `(k - j) * (k + j)`, so it divides one of two positive
  numbers below `2^31 < q`, which is impossible. Hence `59` belongs to the first set.
* An element `m` of the second set satisfies `2^31 - 1 < 2^m - 1`, so `m >= 32`, and `m`, `2^m - 1`
  are prime. Being least in the first set forces `m <= 59`. But `2^m - 1` is composite for the
  primes `m = 37, 41, 43, 47, 53, 59`.
-/

namespace OMA.A225577

theorem prime_8060489 : Nat.Prime 8060489 := by norm_num

theorem dvd_cases {r : ℕ} (hr : r.Prime) (h : r ∣ 3203431780337 - 1) :
    r = 2 ∨ r = 59 ∨ r = 421 ∨ r = 8060489 := by
  have e : 3203431780337 - 1 = 2 ^ 4 * 59 * 421 * 8060489 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    · right; right; left
      exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
  · right; right; right
    exact (Nat.prime_dvd_prime_iff_eq hr prime_8060489).mp h

theorem prime_q : Nat.Prime 3203431780337 := by
  refine lucas_primality 3203431780337 (3 : ZMod 3203431780337) ?_ ?_
  · reduce_mod_char
  · intro r hr hd
    rcases dvd_cases hr hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem inc59 : OMA.S_oeis_a225577.Inc 1073741824 (2 ^ 59 - 1) := by
  intro j k hj hjk hk h
  have hle : j ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hjk.le 2
  have h1 : (2 ^ 59 - 1) ∣ k ^ 2 - j ^ 2 := (Nat.modEq_iff_dvd' hle).mp h
  have h0 : (3203431780337 : ℕ) ∣ 2 ^ 59 - 1 := ⟨179951, by norm_num⟩
  have h2 : (3203431780337 : ℕ) ∣ (k + j) * (k - j) := by
    rw [← Nat.sq_sub_sq]
    exact h0.trans h1
  rcases (Nat.Prime.dvd_mul prime_q).mp h2 with h3 | h3 <;> have := Nat.le_of_dvd (by omega) h3 <;> omega

theorem np59 : ¬ Nat.Prime (2 ^ 59 - 1) := by
  rw [show 2 ^ 59 - 1 = 179951 * 3203431780337 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

end OMA.A225577

open OMA.A225577 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225577.main) := by
  intro H
  obtain ⟨m, h1, h2⟩ := H 1073741824 (by norm_num)
  have hm59 : m ≤ 59 := h1.2 ⟨by norm_num, inc59⟩
  obtain ⟨hp, hM, hlt⟩ := h2.1
  have hm32 : 32 ≤ m := by
    by_contra hc
    have hpow : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hlt hpow
    omega
  have : m < 59 := hm59.lt_of_ne fun h => np59 (h ▸ hM)
  clear h1 h2 hlt
  interval_cases m <;> norm_num at hM
