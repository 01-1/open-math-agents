import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

/-!
# The order of `q` modulo `p` divides twice the exponent

If a prime `p` divides `1 + q ^ e`, then `q ^ e ≡ -1` in `ZMod p`, so `q ^ (2 * e) = 1` and
`orderOf (q : ZMod p) ∣ 2 * e`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2.H1 := by
  intro p q e hp hdvd
  have hz : ((1 + q ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hdvd
  have hcast : ((1 + q ^ e : ℕ) : ZMod p) = 1 + (q : ZMod p) ^ e := by
    push_cast
    ring
  have hqe : (q : ZMod p) ^ e = -1 := by
    rw [hcast] at hz
    linear_combination hz
  refine orderOf_dvd_iff_pow_eq_one.mpr ?_
  rw [mul_comm, pow_mul, hqe]
  norm_num
