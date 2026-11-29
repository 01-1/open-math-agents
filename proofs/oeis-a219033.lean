import OMAStatements.S_oeis_a219033
import Mathlib

namespace OMA.P_oeis_a219033

private lemma sigma_one_base :
    ArithmeticFunction.sigma 1 434 =
      ArithmeticFunction.sigma 1 428 + ArithmeticFunction.sigma 1 6 := by
  decide

private lemma sigma_two_base :
    ArithmeticFunction.sigma 2 434 =
      ArithmeticFunction.sigma 2 428 + ArithmeticFunction.sigma 2 6 := by
  decide

private lemma mem_set_mul_five_pow (n : ℕ) :
    434 * 5 ^ n ∈
      {k : ℕ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ k = x + y ∧
        ArithmeticFunction.sigma 1 k =
          ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y ∧
        ArithmeticFunction.sigma 2 k =
          ArithmeticFunction.sigma 2 x + ArithmeticFunction.sigma 2 y} := by
  refine ⟨428 * 5 ^ n, 6 * 5 ^ n, by positivity, by positivity, by ring, ?_, ?_⟩
  · have hc434 : Nat.Coprime 434 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hc428 : Nat.Coprime 428 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hc6 : Nat.Coprime 6 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc434,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc428,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc6,
      ← add_mul, sigma_one_base]
  · have hc434 : Nat.Coprime 434 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hc428 : Nat.Coprime 428 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hc6 : Nat.Coprime 6 (5 ^ n) := Nat.Coprime.pow_right n (by decide)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc434,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc428,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc6,
      ← add_mul, sigma_two_base]

private lemma main_proof :
    {k : ℕ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ k = x + y ∧
      ArithmeticFunction.sigma 1 k =
        ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y ∧
      ArithmeticFunction.sigma 2 k =
        ArithmeticFunction.sigma 2 x + ArithmeticFunction.sigma 2 y}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 434 * 5 ^ n) ?_
    mem_set_mul_five_pow
  intro m n h
  have hpow : 5 ^ m = 5 ^ n := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 434) h
  exact Nat.pow_right_injective (by omega : 2 ≤ 5) hpow

end OMA.P_oeis_a219033

theorem OMA.solution : type_of% @OMA.S_oeis_a219033.main :=
  OMA.P_oeis_a219033.main_proof
