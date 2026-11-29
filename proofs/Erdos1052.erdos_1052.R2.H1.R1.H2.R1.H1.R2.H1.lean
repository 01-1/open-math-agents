import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1

Reduce mod 3: `p ^ e ≡ (p % 3) ^ e`. If `p ≡ 2` then `p ^ e ≡ 2` for odd `e` and `≡ 1` for even `e`
(as `2² = 4 ≡ 1`); if `p ≡ 1` then `p ^ e ≡ 1`. Hence `1 + p ^ e ≡ 0` exactly in the first case.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H1 := by
  intro p e
  have hodd : p % 3 = 2 → Odd e → p ^ e % 3 = 2 := by
    rintro hp ⟨k, rfl⟩
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have heven : p % 3 = 2 → Even e → p ^ e % 3 = 1 := by
    rintro hp ⟨k, rfl⟩
    rw [Nat.pow_mod, hp, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hone : p % 3 = 1 → p ^ e % 3 = 1 := by
    intro hp
    rw [Nat.pow_mod, hp]
    simp
  refine ⟨fun ⟨hp, he⟩ => ?_, fun h => ?_⟩
  · have := hodd hp he
    omega
  · rcases h with hp | ⟨hp, he⟩
    · have := hone hp
      omega
    · have := heven hp he
      omega
