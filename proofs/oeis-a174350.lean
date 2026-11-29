import OMAStatements.S_oeis_a174350

/-! Successive odd primes differ by a positive even number, and no prime lies between them. -/

open OMA.S_oeis_a174350 in
theorem OMA.solution : type_of% @OMA.S_oeis_a174350.main := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have odd (k : ℕ) (hk : 0 < k) : Odd (k.nth Nat.Prime) :=
    (Nat.prime_nth_prime k).odd_of_ne_two (by
      rw [← Nat.nth_prime_zero_eq_two]
      exact (hm hk).ne')
  have hlt : (j + 1).nth Nat.Prime < (j + 2).nth Nat.Prime := hm (by omega)
  obtain ⟨d, hd⟩ := Nat.Odd.sub_odd (odd (j + 2) (by omega)) (odd (j + 1) (by omega))
  have e1 : prime (j + 2) = (j + 1).nth Nat.Prime := rfl
  have e2 : prime (j + 2 + 1) = (j + 2).nth Nat.Prime := rfl
  have hd2 : ((j + 2).nth Nat.Prime - (j + 1).nth Nat.Prime) / 2 = d := by omega
  have hs : (j + 1).nth Nat.Prime + 2 * d = (j + 2).nth Nat.Prime := by omega
  rw [e1, e2, hd2]
  refine ⟨by omega, Nat.prime_nth_prime _, hs ▸ Nat.prime_nth_prime _, ?_⟩
  intro q hq1 hq2 hq
  have h2 : q < (j + 2).nth Nat.Prime := by omega
  have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := j + 1) h2 hq
  omega
