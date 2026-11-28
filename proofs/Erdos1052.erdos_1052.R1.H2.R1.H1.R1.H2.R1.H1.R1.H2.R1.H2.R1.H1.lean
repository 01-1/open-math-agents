import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Finiteness Bound for Unitary Perfect Numbers by Number of Distinct Prime Factors

By Subbarao–Warren (1966) Theorem 4 (`OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors`),
for every `k : ℕ`, the set of unitary perfect numbers with `k` distinct prime factors is finite,
hence bounded above in `ℕ`. Choosing an upper bound `F k` for each `k` proves `H1`.
-/

namespace Scratch40359H1

theorem exists_bound_by_primeFactors_card :
    ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n ≤ F n.primeFactors.card := by
  have hbdd : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k → n ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).bddAbove
    exact ⟨B, fun n hn => hB hn⟩
  choose F hF using hbdd
  exact ⟨F, fun n hn => hF n.primeFactors.card n ⟨hn, rfl⟩⟩

end Scratch40359H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := Scratch40359H1.exists_bound_by_primeFactors_card
