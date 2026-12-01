import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

/-!
# A divisor is bounded by twice the cofactor

If `p` divides `x` and `p ≤ 2 * (x / p)`, then `p ^ 2 ≤ 2 * x`: multiply the second
inequality by `p` and use `p * (x / p) = x`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hdvd h
  have hx : p * (x / p) = x := Nat.mul_div_cancel' hdvd
  calc p ^ 2 = p * p := by ring
    _ ≤ p * (2 * (x / p)) := Nat.mul_le_mul_left p h
    _ = 2 * (p * (x / p)) := by ring
    _ = 2 * x := by rw [hx]
