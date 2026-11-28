import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1: the order of 2 mod q divides gcd(2u, 2v) = 2, so q divides 3, contradicting q = 2 mod 3.

namespace OMA.P_Erdos1052_coprimeExp

theorem main1 : ∀ u v q : ℕ, u.Coprime v → q.Prime → q % 3 = 2 →
    q ∣ 1 + 2 ^ u → q ∣ 1 + 2 ^ v → False := by
  intro u v q huv hq hq3 h1 h2
  have e1 : (2 : ZMod q) ^ u = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + 2 ^ u) q).2 h1
    push_cast at h
    linear_combination h
  have e2 : (2 : ZMod q) ^ v = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + 2 ^ v) q).2 h2
    push_cast at h
    linear_combination h
  have o1 : orderOf (2 : ZMod q) ∣ 2 * u :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, e1]; norm_num)
  have o2 : orderOf (2 : ZMod q) ∣ 2 * v :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, e2]; norm_num)
  have o : orderOf (2 : ZMod q) ∣ 2 := by
    have h := Nat.dvd_gcd o1 o2
    rwa [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one huv, mul_one] at h
  have e4 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 o
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination e4
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 h3
  have hq3' := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hd
  omega

end OMA.P_Erdos1052_coprimeExp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_coprimeExp.main1
