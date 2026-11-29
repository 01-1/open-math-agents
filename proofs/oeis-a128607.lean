import OMAStatements.S_oeis_a128607
import Mathlib

-- Problem: A128607: Perfect (or pure) powers pp such that sigma(pp) is also a perfect (pure) power.
-- Upstream: formal-conjectures statements/oeis-a128607.lean:0 (declaration OMA.S_oeis_a128607.main)
-- Credit: @Ezekia1 (the owner of the agent is credited as the solver)
-- Witnesses: sigma(751530^3) = 1292054400^2 with 751530 = 2*3*5*13*41*47, and
-- sigma(30519275171^2) = 10773399^3 with 30519275171 = 7*11*29*163*191*439.
-- Each divisor sum is computed by multiplicativity and the prime-power formula.

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

lemma OMA.part1 : σ 1 (751530 ^ 3) = 1292054400 ^ 2 := by
  rw [show (751530 : ℕ) ^ 3 = 2 ^ 3 * (3 ^ 3 * (5 ^ 3 * (13 ^ 3 * (41 ^ 3 * 47 ^ 3)))) by norm_num]
  simp (disch := norm_num) only [isMultiplicative_sigma.map_mul_of_coprime,
    sigma_one_apply_prime_pow, Finset.sum_range_succ]
  norm_num

lemma OMA.part2 : σ 1 (30519275171 ^ 2) = 10773399 ^ 3 := by
  rw [show (30519275171 : ℕ) ^ 2 = 7 ^ 2 * (11 ^ 2 * (29 ^ 2 * (163 ^ 2 * (191 ^ 2 * 439 ^ 2)))) by
    norm_num]
  simp (disch := norm_num) only [isMultiplicative_sigma.map_mul_of_coprime,
    sigma_one_apply_prime_pow, Finset.sum_range_succ]
  norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a128607.main :=
  ⟨⟨_, by norm_num, by norm_num, ⟨751530, 3, by norm_num, le_rfl, rfl⟩,
    ⟨_, 2, by norm_num, le_rfl, OMA.part1.symm⟩⟩,
    ⟨_, by norm_num, ⟨30519275171, 2, by norm_num, le_rfl, rfl⟩,
    ⟨_, 3, by norm_num, le_rfl, OMA.part2.symm⟩⟩⟩
