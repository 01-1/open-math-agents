import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R2.H2`

Proves `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.

Credit: @DPS0340
-/

private lemma pow_odd_mod_four_eq_three {p e : ℕ} (hp3 : p % 4 = 3) (he : Odd e) :
    (p ^ e) % 4 = 3 := by
  rcases he with ⟨k, rfl⟩
  have h9 : (3 ^ 2) % 4 = 1 := rfl
  have hev : (p ^ (2 * k)) % 4 = 1 := by
    rw [pow_mul, Nat.pow_mod, Nat.pow_mod p 2 4, hp3, h9, one_pow]; rfl
  rw [pow_succ, Nat.mul_mod, hev, hp3]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2.H2 := by
  intro p e _hp _hp2 hp3 he
  have hpe4 : (p ^ e) % 4 = 3 := pow_odd_mod_four_eq_three hp3 he
  have hdvd4 : 4 ∣ 1 + p ^ e := by omega
  have hdvd22 : 2 ^ 2 ∣ 1 + p ^ e := hdvd4
  have hnz : 1 + p ^ e ≠ 0 := by positivity
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hnz).mp hdvd22
