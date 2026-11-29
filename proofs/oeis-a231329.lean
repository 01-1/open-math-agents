import OMAStatements.S_oeis_a231329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a231329.main := by
  rintro n ⟨hdvd, hprime⟩
  have hodd : Odd n := by
    by_contra hne
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 hne
    have e : (19 ^ 2) ^ k + (4 ^ 2) ^ k ≡ 16 ^ k + 16 ^ k [MOD 23] :=
      (Nat.ModEq.pow k (by decide)).add (by norm_num; rfl)
    rw [← pow_mul, ← pow_mul, two_mul] at e
    have hp : Nat.Prime 23 := by norm_num
    have h := (Nat.modEq_zero_iff_dvd.1 (e.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd)))
    rw [← two_mul] at h
    rcases hp.dvd_mul.1 h with h | h
    · omega
    · have := hp.dvd_of_dvd_pow h
      omega
  by_contra hnp
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at hprime
  obtain ⟨a, ⟨b, rfl⟩, ha1, han⟩ : ∃ a, a ∣ n ∧ 1 < a ∧ a < n :=
    ⟨n.minFac, n.minFac_dvd, (Nat.minFac_prime hn1).one_lt,
      (Nat.not_prime_iff_minFac_lt (by rcases hodd with ⟨k, rfl⟩; omega)).1 hnp⟩
  obtain ⟨c, hc⟩ : 23 ∣ 19 ^ a + 4 ^ a := Odd.nat_add_dvd_pow_add_pow 19 4 (Nat.odd_mul.1 hodd).1
  obtain ⟨d, hd⟩ : 19 ^ a + 4 ^ a ∣ 19 ^ (a * b) + 4 ^ (a * b) := by
    rw [pow_mul, pow_mul]
    exact Odd.nat_add_dvd_pow_add_pow _ _ (Nat.odd_mul.1 hodd).2
  rw [hd, hc, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)] at hprime
  have : 19 ^ 2 ≤ 19 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have : 19 ^ a < 19 ^ (a * b) := Nat.pow_lt_pow_right (by norm_num) han
  have : 4 ^ a ≤ 4 ^ (a * b) := Nat.pow_le_pow_right (by norm_num) han.le
  rcases Nat.prime_mul_iff.1 hprime with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, mul_one] at hd
    omega
  · subst h
    have : 0 < 4 ^ a := by positivity
    omega
