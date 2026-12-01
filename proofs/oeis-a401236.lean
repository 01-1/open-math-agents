import OMAStatements.S_oeis_a401236

namespace OMA.S_oeis_a401236

private lemma primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma primeAt_ge_two (i : ℕ) : 2 ≤ primeAt i :=
  (primeAt_prime i).two_le

private lemma primeWeight_pos (i : ℕ) : 0 < primeWeight i :=
  Finset.prod_pos fun j _ ↦ (primeAt_prime j).pos

private lemma two_pow_le_primeWeight (k : ℕ) : 2 ^ k ≤ primeWeight k := by
  induction k with
  | zero => simp [primeWeight]
  | succ k ih =>
    rw [pow_succ, primeWeight, Finset.prod_range_succ]
    exact Nat.mul_le_mul ih (primeAt_ge_two k)

private lemma primorialLog_one : primorialLog 1 = 0 := by
  simp [primorialLog]

private lemma primorialLog_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primorialLog (x * y) = primorialLog x + primorialLog y := by
  unfold primorialLog
  have hperm := (Nat.perm_primeFactorsList_mul hx hy).map
    (fun p ↦ primeWeight (Nat.count Nat.Prime p))
  rw [hperm.sum_eq, List.map_append, List.sum_append]

private lemma primorialLog_primeAt (i : ℕ) : primorialLog (primeAt i) = primeWeight i := by
  unfold primorialLog
  rw [Nat.primeFactorsList_prime (primeAt_prime i), List.map_singleton, List.sum_singleton,
    primeAt, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i]

private lemma primorialLog_primeAt_pow (i d : ℕ) :
    primorialLog (primeAt i ^ d) = d * primeWeight i := by
  induction d with
  | zero => simp [primorialLog_one]
  | succ d ih =>
    rw [pow_succ, primorialLog_mul (pow_ne_zero d (primeAt_prime i).ne_zero)
      (primeAt_prime i).ne_zero, ih, primorialLog_primeAt, Nat.succ_mul]

private lemma primorialLog_prod_primeAt_pow (d : ℕ → ℕ) (k : ℕ) :
    primorialLog (∏ i ∈ Finset.range k, primeAt i ^ d i) =
      ∑ i ∈ Finset.range k, d i * primeWeight i := by
  induction k with
  | zero => simp [primorialLog_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hprod_ne : (∏ i ∈ Finset.range k, primeAt i ^ d i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (primeAt_prime j).ne_zero
    have hpow_ne : primeAt k ^ d k ≠ 0 := pow_ne_zero _ (primeAt_prime k).ne_zero
    rw [primorialLog_mul hprod_ne hpow_ne, ih, primorialLog_primeAt_pow]

private lemma sum_primeDigit_mul_weight (m k : ℕ) :
    ∑ i ∈ Finset.range k, primeDigit m i * primeWeight i = m % primeWeight k := by
  induction k with
  | zero => simp [primeWeight, Nat.mod_one]
  | succ k ih =>
    have hW : primeWeight (k + 1) = primeWeight k * primeAt k := by
      simp [primeWeight, Finset.prod_range_succ]
    rw [Finset.sum_range_succ, ih, hW, primeDigit, Nat.mod_mul, mul_comm (primeWeight k)]

private lemma primorialLog_primorialExp (m : ℕ) : primorialLog (primorialExp m) = m := by
  unfold primorialExp
  rw [primorialLog_prod_primeAt_pow, sum_primeDigit_mul_weight]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self) (two_pow_le_primeWeight m))

end OMA.S_oeis_a401236

theorem OMA.solution : type_of% @OMA.S_oeis_a401236.main := by
  intro n
  open OMA.S_oeis_a401236 in
  rw [a, primorialLog_primorialExp]
  exact (Nat.find_spec (Nat.exists_infinite_primes (primeWeight n + 2))).2
