import OMAStatements.S_oeis_a243362

/-!
Conjecture 2 of https://oeis.org/A243362 fails at 97000006 = 2 * 48500003.
Its divisors contribute the nonzero digits 1, 2, 4853 and 976, respectively.
-/

namespace OMA.S_oeis_a243362

private theorem witness_divisors :
    Nat.divisors 97000006 = {1, 2, 48500003, 97000006} := by
  have hp : Nat.Prime 48500003 := by norm_num
  have hc : Nat.Coprime 2 48500003 := by decide
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [Nat.mem_divisors]
  · change (2 * 48500003 : ℕ).divisors.card ≤ _
    rw [hc.card_divisors_mul, Nat.prime_two.divisors, hp.divisors]
    decide

theorem counterexample : IsTerm 97000006 ∧ ¬ Nat.Prime 97000006 := by
  constructor
  · refine ⟨by decide, ?_⟩
    rw [witness_divisors]
    decide +kernel
  · norm_num

end OMA.S_oeis_a243362

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243362.main) := by
  intro h
  have hmem : 97000006 ∈ {n : ℕ | OMA.S_oeis_a243362.IsTerm n ∧ 1 < n ∧ ¬ n.Prime} :=
    ⟨OMA.S_oeis_a243362.counterexample.1, by decide, OMA.S_oeis_a243362.counterexample.2⟩
  rw [h.2] at hmem
  norm_num at hmem
