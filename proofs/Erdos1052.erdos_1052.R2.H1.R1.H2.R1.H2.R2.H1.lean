import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2
import Mathlib

namespace E1052W48095H1

lemma pow_mod_three_of_one {p : ℕ} (hp : p % 3 = 1) (e : ℕ) : (p ^ e) % 3 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

lemma sq_pow_mod_three_of_two {p : ℕ} (hp : p % 3 = 2) (k : ℕ) : (p ^ (k + k)) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : k + 1 + (k + 1) = (k + k) + 2 := by omega
    have hsq : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp]
    rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]

end E1052W48095H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    have hexp : 2 * k + 1 = (k + k) + 1 := by omega
    have hmod : (p ^ (2 * k + 1)) % 3 = 2 := by
      rw [hexp, pow_succ, Nat.mul_mod, E1052W48095H1.sq_pow_mod_three_of_two hp k, hp]
    omega
  · intro h
    have hmod : (p ^ e) % 3 = 1 := by
      rcases h with hp1 | ⟨hp2, k, rfl⟩
      · exact E1052W48095H1.pow_mod_three_of_one hp1 e
      · exact E1052W48095H1.sq_pow_mod_three_of_two hp2 k
    omega
