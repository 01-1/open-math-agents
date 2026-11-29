import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2
-- Credit: @jaredwilder
-- H3 := ∀ p k : ℕ, 3 ≤ p → p.Prime →     (∀ i ≤ k, (2^i * (p-1) + 1).Prime) → k < p

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro p k hp hpprime hchain
  by_contra! hkp
  letI : Fact p.Prime := ⟨hpprime⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hh := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h2
  have hd : p ∣ 2^(p-1)*(p-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    rw [hf, ZMod.natCast_self]
    ring
  have hprime := hchain (p-1) (by omega)
  have he := (Nat.prime_dvd_prime_iff_eq hpprime hprime).mp hd
  have hpow : 2 ≤ 2^(p-1) := by
    calc
      2 = 2^1 := by norm_num
      _ ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := Nat.mul_le_mul_right (p-1) hpow
  omega
