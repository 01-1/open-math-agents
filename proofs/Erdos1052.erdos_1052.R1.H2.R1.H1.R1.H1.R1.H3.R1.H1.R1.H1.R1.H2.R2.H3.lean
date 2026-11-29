import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H3: by Fermat, p divides 2^(p-1) (p-1) + 1, which exceeds p, so the chain breaks at i = p - 1.

namespace OMA.P_Erdos1052_chain

theorem chain_short : ∀ p k : ℕ, 3 ≤ p → p.Prime →
    (∀ i ≤ k, (2^i * (p-1) + 1).Prime) → k < p := by
  intro p k hp3 hp hall
  by_contra hk
  have h := hall (p - 1) (by omega)
  have hcop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hf
  have hmod : 2 ^ (p - 1) % p = 1 := by
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    unfold Nat.ModEq at hf
    omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hdm := Nat.div_add_mod (2 ^ (q + 1 - 1)) (q + 1)
  rw [hmod] at hdm
  rw [Nat.add_sub_cancel] at hdm h
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ q = (q + 1) * t + 1 := ⟨2 ^ q / (q + 1), hdm.symm⟩
  have h4 : 2 ≤ 2 ^ q := by
    have h5 : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using h5
  have ht1 : 1 ≤ t := by
    by_contra h0
    have h00 : t = 0 := by omega
    rw [h00] at ht
    omega
  have hd : (q + 1) ∣ 2 ^ q * q + 1 := ⟨1 + t * q, by rw [ht]; ring⟩
  have heq := (Nat.prime_dvd_prime_iff_eq hp h).1 hd
  have hbig : q + 1 < 2 ^ q * q + 1 := by nlinarith
  omega

end OMA.P_Erdos1052_chain

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H3 :=
  OMA.P_Erdos1052_chain.chain_short
