import OMAStatements.S_oeis_a254748
import Mathlib

/-! Reduction oeis-a254748.R1 of A254748: perfect numbers have no superdivisor.

Write `d = n / k` for a divisor `k` of `n > 1`. Proved here, for every `n > 1` (perfect or not):
`d = 1` is never a superdivisor quotient (it would force `n + 1 ∣ 2`), and an even `d` never is
(working modulo `d + n`, where `n ≡ -d`, the first and third conditions give `d + n ∣ 2 d`, hence
`d = n`, and then `2 n ∣ n ^ n + n` fails for even `n`). What remains: `H1`, that there is no odd
perfect number (this is forced: for odd `n` the divisor `k = 1` is always a superdivisor), and `H2`,
the case of an odd quotient `d > 1` of an even perfect number (by Euclid-Euler, `d` is then the
Mersenne prime factor). -/

namespace OMA.R_oeis_a254748_R1

/-- There is no odd perfect number. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n

/-- An odd divisor `d > 1` of an even perfect number `n` fails one of the three divisibilities. -/
def H2 : Prop := ∀ n d : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n → d ∣ n → Odd d → 1 < d →
  ¬ ((d + n) ∣ d ^ d + n ∧ (d + n) ∣ d ^ n + d ∧ (d + n) ∣ n ^ d + d)

lemma not_one (n : ℕ) (hn : 1 < n) (h2 : (1 + n) ∣ 1 ^ n + 1) : False := by
  have h : 1 + n ≤ 1 ^ n + 1 := Nat.le_of_dvd (by positivity) h2
  simp at h
  omega

lemma two_mul_dvd (n d : ℕ) (hd : Even d) (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) :
    (d + n) ∣ 2 * d := by
  have e1 : ((d : ℤ) + n) ∣ (d : ℤ) ^ d + n := by exact_mod_cast h1
  have e3 : ((d : ℤ) + n) ∣ (n : ℤ) ^ d + d := by exact_mod_cast h3
  have e0 : ((n : ℤ) - (-(d : ℤ))) ∣ (n : ℤ) ^ d - (-(d : ℤ)) ^ d := sub_dvd_pow_sub_pow _ _ _
  rw [Even.neg_pow hd] at e0
  have e0' : ((d : ℤ) + n) ∣ (n : ℤ) ^ d - (d : ℤ) ^ d := by
    have : (n : ℤ) - (-(d : ℤ)) = (d : ℤ) + n := by ring
    rwa [this] at e0
  have key : ((d : ℤ) + n) ∣ 2 * (d : ℤ) := by
    have h := dvd_add (dvd_sub (dvd_sub e3 e0') e1) (dvd_refl ((d : ℤ) + n))
    have : (n : ℤ) ^ d + d - ((n : ℤ) ^ d - (d : ℤ) ^ d) - ((d : ℤ) ^ d + n) + ((d : ℤ) + n)
        = 2 * (d : ℤ) := by ring
    rwa [this] at h
  exact_mod_cast key

lemma not_even (n d : ℕ) (hn : 1 < n) (hdn : d ∣ n) (hd0 : 0 < d) (hd : Even d)
    (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) : False := by
  have h2d := two_mul_dvd n d hd h1 h3
  have hle : d + n ≤ 2 * d := Nat.le_of_dvd (by omega) h2d
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  have hdn' : d = n := by omega
  subst hdn'
  obtain ⟨j, hj⟩ := hd
  have hpow : (d + d) ∣ d ^ d := by
    have hsplit : d ^ d = d * d ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 2 ∣ d ^ (d - 1) := by
      have : 2 ∣ d := ⟨j, by omega⟩
      exact dvd_pow this (by omega)
    obtain ⟨c, hc⟩ := h2
    rw [hsplit, hc]
    exact ⟨c, by ring⟩
  have hdd : (d + d) ∣ d := (Nat.dvd_add_right hpow).mp h1
  have := Nat.le_of_dvd (by omega) hdd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254748.main := by
  intro h1 h2 n hperf k hk hsup
  have hn : 1 < n := hperf.1
  have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hdn : n / k ∣ n := Nat.div_dvd_of_dvd hkn
  have hd0 : 0 < n / k :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hkn) (Nat.pos_of_dvd_of_pos hkn (by omega))
  obtain ⟨c1, c2, c3⟩ := hsup
  have heven : Even n := h1 n hperf
  rcases Nat.even_or_odd (n / k) with he | ho
  · exact not_even n (n / k) hn hdn hd0 he c1 c3
  · by_cases hone : n / k = 1
    · rw [hone] at c2
      exact not_one n hn c2
    · exact h2 n (n / k) hperf heven hdn ho (by omega) ⟨c1, c2, c3⟩

end OMA.R_oeis_a254748_R1
