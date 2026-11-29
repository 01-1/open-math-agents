import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2

/-!
# Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H1

Write `r = p + d` and `n = c p r + i`.
* `n = p² c + (c p d + i)` with `c p d + i < p²` (as `c d < p`, `i < p`), so `n % p² = c p d + i`, and
  `p² ≤ 2 c p d` follows from `p ≤ 2 c d`.
* `n + c d r = r² c + i`, and `r ≤ c d r ≤ r² - r` (as `1 ≤ c d < p < r`), so
  `n % r² = r² + i - c d r`, and `r² ≤ 2 (r² + i - c d r)` follows from `2 c d ≤ r`.
-/

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro i c p r hc hi ⟨hpr, hcd, hp2, h2r⟩
  dsimp only
  obtain ⟨d, rfl⟩ : ∃ d, r = p + d := ⟨r - p, by omega⟩
  have hd : p + d - p = d := by omega
  rw [hd] at hcd hp2 h2r
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hcd1 : (c' + 1) * d + 1 ≤ p := Nat.succ_le_of_lt hcd
  constructor
  · have h1 : (c' + 1) * p * d + i < p ^ 2 := by
      nlinarith [Nat.mul_le_mul_left p hcd1]
    have e1 : (c' + 1) * p * (p + d) + i = ((c' + 1) * p * d + i) + p ^ 2 * (c' + 1) := by ring
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    nlinarith [Nat.mul_le_mul_left p hp2]
  · set R := p + d with hR
    have hcdR : (c' + 1) * d + 1 ≤ R := le_trans hcd1 (by omega)
    have hA_le : (c' + 1) * d * R + R ≤ R ^ 2 := by
      nlinarith [Nat.mul_le_mul_left R hcdR]
    have hpos : 1 ≤ (c' + 1) * d := by
      rcases Nat.eq_zero_or_pos ((c' + 1) * d) with h | h
      · rw [h] at hp2
        omega
      · exact h
    have hA_ge : R ≤ (c' + 1) * d * R := Nat.le_mul_of_pos_left R hpos
    have h2A : 2 * ((c' + 1) * d * R) ≤ R ^ 2 := by
      nlinarith [Nat.mul_le_mul_left R h2r]
    have hid : (c' + 1) * p * R + (c' + 1) * d * R = R ^ 2 * c' + R ^ 2 := by
      rw [hR]
      ring
    generalize hP : (c' + 1) * p * R = P at hid ⊢
    generalize hA : (c' + 1) * d * R = A at hid hA_le hA_ge h2A
    generalize hB : R ^ 2 = B at hid hA_le h2A ⊢
    have hlt : i < A := by omega
    have hn : P + i = (B + i - A) + B * c' := by
      generalize B * c' = Q at hid ⊢
      omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
