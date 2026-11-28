import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R1.H2: with a = 4k, (2^(2k))^2 = -1 mod p, so -1 is a square mod the odd prime p and p is 1 mod 4.

namespace OMA.P_Erdos1052_fourdvd

theorem step : ∀ a : ℕ, 5 ≤ a → 4 ∣ a →
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 4 = 1 := by
  intro a ha h4 p hp hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := h4
  have h0 := (ZMod.natCast_eq_zero_iff (2^(4*k)+1) p).mpr hdvd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨2^(2*k), by linear_combination (-1 : ZMod p) * h0⟩
  have h4' := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2^(4*k) := dvd_pow_self 2 (by omega)
    have h2 := (Nat.dvd_add_right h1).mp hdvd
    omega
  have hodd := hp.eq_one_or_self_of_dvd 2
  have h5 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he.two_dvd).symm hp2
    · exact Nat.odd_iff.mp ho
  omega

end OMA.P_Erdos1052_fourdvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R1.H2 :=
  OMA.P_Erdos1052_fourdvd.step
