import OMAStatements.S_oeis_a253178

/- The base is 2 modulo the first six divisors and −2 modulo 6700417.
   The exponent classes are obtained by successively splitting the
   class k ≡ −1 modulo each power of two. -/

namespace OMA.S_oeis_a253178

private theorem composite_of_residue {k p d r b : ℕ} (hk : 1 ≤ k)
    (hp : 2 ≤ p) (hp' : p < 12576017419215635147)
    (hr : k % d = r) (hb : 12576017419215635147 ≡ b [MOD p])
    (hperiod : b ^ d ≡ 1 [MOD p]) (hdiv : 2 * b ^ r + 1 ≡ 0 [MOD p]) :
    ¬ Nat.Prime (2 * 12576017419215635147 ^ k + 1) := by
  have hpower : b ^ k ≡ b ^ r [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k d, hr, pow_add, pow_mul]
    simpa using (hperiod.pow (k / d)).mul_left (b ^ r)
  have hd := Nat.modEq_zero_iff_dvd.mp
    ((((hb.pow k).trans hpower).mul_left 2).add_right 1 |>.trans hdiv)
  have hlarge : 12576017419215635147 ≤ 12576017419215635147 ^ k := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ (12576017419215635147 : ℕ) by decide) hk)
  exact Nat.not_prime_of_dvd_of_lt hd hp (by omega)

end OMA.S_oeis_a253178

open OMA.S_oeis_a253178 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253178.main) := by
  intro h
  obtain ⟨k, hk, hprime⟩ := h 8384011612810423431 (by decide)
  have ha : a007494 8384011612810423431 = 12576017419215635147 := by decide
  rw [ha] at hprime
  by_cases h2 : k % 2 = 0
  · exact composite_of_residue hk (p := 3) (b := 2)
      (by decide) (by decide) h2 (by decide) (by decide) (by decide) hprime
  by_cases h4 : k % 4 = 1
  · exact composite_of_residue hk (p := 5) (b := 2)
      (by decide) (by decide) h4 (by decide) (by decide) (by decide) hprime
  by_cases h8 : k % 8 = 3
  · exact composite_of_residue hk (p := 17) (b := 2)
      (by decide) (by decide) h8 (by decide) (by decide) (by decide) hprime
  by_cases h16 : k % 16 = 7
  · exact composite_of_residue hk (p := 257) (b := 2)
      (by decide) (by decide) h16 (by decide) (by decide) (by decide) hprime
  by_cases h32 : k % 32 = 15
  · exact composite_of_residue hk (p := 65537) (b := 2)
      (by decide) (by decide) h32 (by decide) (by decide) (by decide) hprime
  by_cases h64 : k % 64 = 31
  · exact composite_of_residue hk (p := 641) (b := 2)
      (by decide) (by decide) h64 (by decide) (by decide) (by decide) hprime
  have hlast : k % 64 = 63 := by omega
  exact composite_of_residue hk (p := 6700417) (b := 6700415)
    (by decide) (by decide) hlast (by decide) (by decide) (by decide) hprime
