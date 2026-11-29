import OMAStatements.S_oeis_a378616
import Mathlib
open OMA.S_oeis_a378616

theorem OMA.solution : type_of% @OMA.S_oeis_a378616.main := by
  intro n hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  rw [a, InA159611, Nat.findGreatest_eq_iff]
  generalize prime n = p at hp ⊢
  have h2 := hp.two_le
  -- p - 1 is a prime power exactly when p is a Fermat prime
  suffices IsPrimePow (p - 1) ↔ ∃ m, p = 2 ^ 2 ^ m + 1 by
    simp only [← this, hn, true_and]
    refine ⟨fun h => h.2.1 (by omega), fun h => ⟨by omega, fun _ => h, ?_⟩⟩
    intro m _ _
    rw [show m = p by omega]
    exact not_not.2 hp.isPrimePow
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, k, hr, hk, hrk⟩ := (isPrimePow_nat_iff _).1 h
    have := Nat.one_lt_pow hk.ne' hr.one_lt
    have := hp.eq_two_or_odd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1
      (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ r ^ k))
    obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime one_lt_two hk.ne'
      (by rwa [show 2 ^ k + 1 = p by omega])
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    rw [Nat.add_sub_cancel]
    exact Nat.prime_two.isPrimePow.pow (by positivity)
