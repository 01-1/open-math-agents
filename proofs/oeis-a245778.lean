import OMAStatements.S_oeis_a245778
import Mathlib

-- The conjecture fails at n = a(19) = 2805112815395742720 = 2^10 3^10 5 11 23 89 107 3851 (Max Alekseyev,
-- OEIS A245778: A009194(a(19)) < A009194(a(18))): n/tau(n) - sigma(n)/n = n/7744 - 11730471773473105920/n
-- = 362230477194694 is an integer, but m = a(18) = 1377514502970107040 = 2^5 3^4 5 7^2 11^2 19^4 151 911 < n
-- has gcd(m, sigma(m)) = 275502900594021408 > 255010255945067520 = gcd(n, sigma(n)), so n is not a record.

namespace OMA.P21A245778

lemma sn : OMA.S_oeis_a245778.divisorSum 2805112815395742720 = 11730471773473105920 := by
  show ∑ d ∈ Nat.divisors 2805112815395742720, d = 11730471773473105920
  rw [← ArithmeticFunction.sigma_one_apply, show (2805112815395742720 : ℕ) = 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1 * 107 ^ 1 * 3851 ^ 1 by norm_num]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1 * 107 ^ 1) (n := 3851 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1) (n := 107 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1) (n := 89 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1) (n := 23 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1) (n := 11 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10) (n := 5 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10) (n := 3 ^ 10) (by norm_num)]
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 10) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 10) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 5) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 11) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 23) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 89) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 107) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 3851) (i := 1) (by norm_num)]
  simp [Finset.sum_range_succ]

lemma tn : (Nat.divisors 2805112815395742720).card = 7744 := by
  rw [← ArithmeticFunction.sigma_zero_apply, show (2805112815395742720 : ℕ) = 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1 * 107 ^ 1 * 3851 ^ 1 by norm_num]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1 * 107 ^ 1) (n := 3851 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1 * 89 ^ 1) (n := 107 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1 * 23 ^ 1) (n := 89 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1 * 11 ^ 1) (n := 23 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10 * 5 ^ 1) (n := 11 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10 * 3 ^ 10) (n := 5 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 10) (n := 3 ^ 10) (by norm_num)]
  simp only [ArithmeticFunction.sigma_zero_apply_prime_pow (p := 2) (i := 10) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 3) (i := 10) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 5) (i := 1) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 11) (i := 1) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 23) (i := 1) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 89) (i := 1) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 107) (i := 1) (by norm_num), ArithmeticFunction.sigma_zero_apply_prime_pow (p := 3851) (i := 1) (by norm_num)]
  all_goals norm_num

lemma sm : OMA.S_oeis_a245778.divisorSum 1377514502970107040 = 6612069614256513792 := by
  show ∑ d ∈ Nat.divisors 1377514502970107040, d = 6612069614256513792
  rw [← ArithmeticFunction.sigma_one_apply, show (1377514502970107040 : ℕ) = 2 ^ 5 * 3 ^ 4 * 5 ^ 1 * 7 ^ 2 * 11 ^ 2 * 19 ^ 4 * 151 ^ 1 * 911 ^ 1 by norm_num]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4 * 5 ^ 1 * 7 ^ 2 * 11 ^ 2 * 19 ^ 4 * 151 ^ 1) (n := 911 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4 * 5 ^ 1 * 7 ^ 2 * 11 ^ 2 * 19 ^ 4) (n := 151 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4 * 5 ^ 1 * 7 ^ 2 * 11 ^ 2) (n := 19 ^ 4) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4 * 5 ^ 1 * 7 ^ 2) (n := 11 ^ 2) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4 * 5 ^ 1) (n := 7 ^ 2) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5 * 3 ^ 4) (n := 5 ^ 1) (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (m := 2 ^ 5) (n := 3 ^ 4) (by norm_num)]
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 5) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 4) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 5) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 7) (i := 2) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 11) (i := 2) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 19) (i := 4) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 151) (i := 1) (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (p := 911) (i := 1) (by norm_num)]
  simp [Finset.sum_range_succ]

end OMA.P21A245778

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245778.main) := by
  intro h
  have hterm : OMA.S_oeis_a245778.isTerm 2805112815395742720 :=
    ⟨362230477194694, by rw [OMA.P21A245778.tn, OMA.P21A245778.sn]; norm_num⟩
  have hrec := h 2805112815395742720 (by norm_num) hterm 1377514502970107040 (by norm_num) (by norm_num)
  rw [OMA.P21A245778.sm, OMA.P21A245778.sn] at hrec
  norm_num at hrec
