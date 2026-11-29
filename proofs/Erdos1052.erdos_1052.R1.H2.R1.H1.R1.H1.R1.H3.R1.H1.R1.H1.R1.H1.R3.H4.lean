import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3
import Mathlib.NumberTheory.Multiplicity

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R3.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R3
-- Credit: @jaredwilder
-- H4 := ∀ a : ℕ, padicValNat 3 (2^a+1) ≤ padicValNat 3 a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H4 := by
  intro a
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases Nat.even_or_odd a with ⟨k,rfl⟩ | h
  · rw [padicValNat.eq_zero_of_not_dvd]
    · omega
    · intro hd
      have h' := (ZMod.natCast_eq_zero_iff (2^(k+k)+1) 3).2 hd
      push_cast at h'
      rw [← two_mul, pow_mul] at h'
      rw [show (2 : ZMod 3)^2 = 1 by decide, one_pow] at h'
      exact (by decide : (2 : ZMod 3) ≠ 0) h'
  · have hv := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) h
    simpa [one_pow, show padicValNat 3 3 = 1 by exact padicValNat.self (by decide), Nat.add_comm] using hv.le
