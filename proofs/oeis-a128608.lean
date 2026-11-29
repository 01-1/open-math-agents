import OMAStatements.S_oeis_a128608
import Mathlib







open scoped ArithmeticFunction.sigma
open ArithmeticFunction

lemma OMA.part1 : σ 1 (751530 ^ 3) = 1292054400 ^ 2 := by
  rw [show (751530 : ℕ) ^ 3 = 2 ^ 3 * (3 ^ 3 * (5 ^ 3 * (13 ^ 3 * (41 ^ 3 * 47 ^ 3)))) by norm_num]
  simp (disch := norm_num) only [isMultiplicative_sigma.map_mul_of_coprime,
    sigma_one_apply_prime_pow, Finset.sum_range_succ]
  norm_num

open OMA.S_oeis_a128608 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128608.main) := by
  intro h
  have ht : IsTerm (751530 ^ 3) := by
    refine ⟨by norm_num, ⟨751530, 3, by norm_num, by norm_num, rfl⟩,
      ⟨1292054400, 2, by norm_num, by norm_num, OMA.part1.symm⟩⟩
  have he := h.1 _ ht (by norm_num) (by norm_num)
  have hd : 3 ∣ egcd (751530 ^ 3) := by
    apply Finset.dvd_gcd
    intro p _
    rw [Nat.factorization_pow]
    simp
  rw [he] at hd
  norm_num at hd