import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R2.H1`

Proves `(1 + p ^ e).factorization 2 = 1` for odd primes `p` whenever `Even e ∨ p % 4 = 1`.
Credit: @DPS0340
-/

private lemma pow_mod_four_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Even e ∨ p % 4 = 1) : (p ^ e) % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | hp1
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h1 | h3
    · have h1sq : (1 ^ 2) % 4 = 1 := rfl
      rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 4, h1, h1sq, one_pow]; rfl
    · have h9 : (3 ^ 2) % 4 = 1 := rfl
      rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 4, h3, h9, one_pow]; rfl
  · rw [Nat.pow_mod, hp1, one_pow]; rfl

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R2.H1 := by
  intro p e hp hp2 hcond
  have hpe4 : (p ^ e) % 4 = 1 := pow_mod_four_eq_one hp hp2 hcond
  have hm4 : (1 + p ^ e) % 4 = 2 := by omega
  have hdvd2 : 2 ∣ 1 + p ^ e := by omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hnz : 1 + p ^ e ≠ 0 := by positivity
  have hpos : 0 < (1 + p ^ e).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hnz hdvd2
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hnz).mpr h2)
  omega
