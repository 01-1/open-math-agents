import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3
import Mathlib

/-! The 3-adic valuation of a power sum, by LTE in the odd case. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R3.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R3
-- Credit: @jaredwilder
-- H4 := ∀ a : ℕ, padicValNat 3 (2^a+1) ≤ padicValNat 3 a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H4 := by
  intro a
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨b, rfl⟩ := he
    have hm : (2^(b+b)+1) % 3 = 2 := by
      rw [← two_mul, pow_mul]
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    have hn : ¬ 3 ∣ (2^(b+b)+1) := by omega
    rw [padicValNat.eq_zero_of_not_dvd hn]
    omega
  · have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd 3) (by decide) (by decide) ho
    simp only [one_pow, show padicValNat 3 (2+1) = 1 from padicValNat.self (by decide)] at h
    omega

