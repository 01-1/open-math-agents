import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R2

/-!
# Peeling one factor of `p` from a valuation

For a prime `p` dividing a nonzero `m`, writing `m = p * (m / p)` turns `v_p(m)` into
`v_p(m / p) + 1` by `padicValNat_base_mul`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R2.H1 := by
  intro m p hp hdvd hm
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
  have hm' : m / p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hm hmul.symm
  rw [← hmul, padicValNat_base_mul hp.one_lt hm',
    Nat.mul_div_cancel_left _ hp.pos]
