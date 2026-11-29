import OMAStatements.S_oeis_a007645
import Mathlib
open OMA.S_oeis_a007645
-- Golfed version: p ∣ k^2+k+1 makes k a cube root of unity mod p (so p = 3 or p = 1 mod 3);
-- conversely an element of order 3 in (ZMod p)ˣ gives such a k.
theorem OMA.solution : type_of% @OMA.S_oeis_a007645.main := fun p => by
  have m {k : ℕ} (hp : p.Prime) (h : p ∣ k ^ 2 + k + 1) : p % 3 = 0 ∨ p % 3 = 1 := by
    by_contra c
    have := Fact.mk hp
    have hz : (k : ZMod p) ^ 2 + k + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 h
    have hf := ZMod.pow_card_sub_one_eq_one (a := (k : ZMod p)) fun h0 => by simp [h0] at hz
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m + 1 := ⟨(p - 1) / 3, by have := hp.two_le; omega⟩
    rw [hm, pow_succ, pow_mul, show (k : ZMod p) ^ 3 = 1 by linear_combination ((k : ZMod p) - 1) * hz, one_pow, one_mul] at hf
    rw [hf] at hz
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff 3 p).1 (by push_cast; linear_combination hz))
    omega
  constructor
  · rintro ⟨hp, h⟩
    have : ∃ k, p ∣ k ^ 2 + k + 1 := by
      rcases h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
        exact ⟨1, by norm_num⟩
      · have := Fact.mk hp
        obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by rw [ZMod.card_units]; omega)
        have h3 : (u : ZMod p) ^ 3 = 1 := by simpa using congrArg Units.val (hu ▸ pow_orderOf_eq_one u : u ^ 3 = 1)
        refine ⟨(u : ZMod p).val, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
        push_cast [ZMod.natCast_zmod_val]
        refine (mul_eq_zero.1 (by linear_combination h3 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0)).resolve_left (sub_ne_zero.2 fun h1 => ?_)
        rw [Units.val_eq_one.1 h1, orderOf_one] at hu
        omega
    by_cases hA : IsA002383 p
    · exact .inl hA
    · exact .inr ⟨⟨hp, this⟩, hA⟩
  · rintro (⟨hp, k, rfl⟩ | ⟨⟨hp, k, hk⟩, -⟩)
    · exact ⟨hp, m hp dvd_rfl⟩
    · exact ⟨hp, m hp hk⟩
