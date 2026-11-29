import OMAStatements.S_oeis_a256370
import Mathlib

namespace OMA.P_oeis_a256370

open OMA.S_oeis_a256370

theorem f_modEq {n r m : ℕ} (h : n ≡ r [MOD m]) : f n ≡ f r [MOD m] := by
  unfold f
  exact ((((h.pow 4).add ((h.add_right 1).pow 4)).add ((h.add_right 2).pow 4)).add
    ((h.add_right 3).pow 4)).add ((h.add_right 4).pow 4)

theorem f_gt (n : ℕ) : 3 < f n := by
  unfold f
  have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (n + 3) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (n + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

theorem not_prime_of_dvd {n d : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (h : d ∣ f n) :
    ¬ Nat.Prime (f n) := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq (p := d) (by interval_cases d <;> norm_num) hp).1 h
  have := f_gt n
  omega

theorem main : ∀ n : ℕ, n ∈ S → n % 6 = 1 := by
  rintro n ⟨_, hp⟩
  by_contra hne
  have hcases : n % 2 = 0 ∨ n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h | h
  · have h1 : n ≡ 0 [MOD 2] := h
    have h2 : f n ≡ f 0 [MOD 2] := f_modEq h1
    exact not_prime_of_dvd (d := 2) (by norm_num) (by norm_num)
      ((Nat.modEq_zero_iff_dvd).1 (h2.trans (by decide))) hp
  · have h1 : n ≡ 0 [MOD 3] := h
    have h2 : f n ≡ f 0 [MOD 3] := f_modEq h1
    exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num)
      ((Nat.modEq_zero_iff_dvd).1 (h2.trans (by decide))) hp
  · have h1 : n ≡ 2 [MOD 3] := h
    have h2 : f n ≡ f 2 [MOD 3] := f_modEq h1
    exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num)
      ((Nat.modEq_zero_iff_dvd).1 (h2.trans (by decide))) hp

end OMA.P_oeis_a256370

theorem OMA.solution : type_of% @OMA.S_oeis_a256370.main := OMA.P_oeis_a256370.main
