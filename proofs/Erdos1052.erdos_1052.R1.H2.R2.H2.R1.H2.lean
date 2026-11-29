import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H2
-- Credit: @josephcsoti
-- Uses helper lemmas declared in the merged reductions Erdos1052.erdos_1052.R1 and
-- Erdos1052.erdos_1052.R1.H2.R2 (prod_eq_two_mul, card_primeFactors_le, two_dvd_of_isUnitaryPerfect, ...).

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

namespace OMA.E1Aux

lemma two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n :=
    (dvd_pow_self 2 (by omega)).trans (pow_padicValNat_dvd (p := 2) (n := n))
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩

lemma split_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∧
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  constructor
  · ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro p hR hS
    exact (Finset.mem_filter.mp hR).2.2 (Finset.mem_filter.mp hS).2.2

lemma split_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + 2 ^ padicValNat 2 n) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      2 ^ (padicValNat 2 n + 1) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem := two_mem hn
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hunion, hdisj⟩ := split_facts hn
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
    hunion, Finset.prod_union hdisj, hf2] at hbal
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
    hunion, Finset.prod_union hdisj, hf2] at hself
  have hS1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  have hS2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  rw [hS1] at hbal
  rw [hS2] at hself
  rw [mul_assoc, hbal]
  conv_lhs => rw [← hself]
  rw [pow_succ]
  ring

end OMA.E1Aux

open OMA.E1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H2 := by
  intro n hn ha4 h5
  obtain ⟨hunion, hdisj⟩ := split_facts hn
  have hc := card_odd_primeFactors_le hn
  rw [Finset.filter_ne', hunion, Finset.card_union_of_disjoint hdisj] at hc
  exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn.2.ne'⟩, split_balance hn,
    by omega⟩
