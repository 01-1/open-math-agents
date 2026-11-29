import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2
import Mathlib

namespace E1052W48095H2

lemma sq_pow_mod_three_of_two {p : ℕ} (hp : p % 3 = 2) (k : ℕ) : (p ^ (k + k)) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : k + 1 + (k + 1) = (k + k) + 2 := by omega
    have hsq : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp]
    rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]

end E1052W48095H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp2, k, hk⟩ := (Finset.mem_filter.mp hp).2
        have hexp : e p = (k + k) + 1 := by omega
        have hmod : (p ^ e p) % 3 = 2 := by
          rw [hexp, pow_succ, Nat.mul_mod, E1052W48095H2.sq_pow_mod_three_of_two hp2 k, hp2]
        have hdvd : 3 ∣ 1 + p ^ e p := by omega
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp hdvd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
