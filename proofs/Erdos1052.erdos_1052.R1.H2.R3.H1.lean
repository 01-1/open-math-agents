import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

/-!
# Quantitative Upper Bound on Even Unitary Perfect Numbers by Odd Prime Factor Count

By Subbarao–Warren (1966), Theorem 4 (`OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors`),
for every `k`, the set of unitary perfect numbers with `k + 1` distinct prime factors is finite
and hence bounded above in `ℕ`. Since `1 ≤ padicValNat 2 n` implies `2 ∈ n.primeFactors`, we have
`n.primeFactors.card = (n.primeFactors.erase 2).card + 1`, proving `H1`.
-/

namespace ScratchR1H2R2H1

theorem bound_by_odd_primeFactors_card :
    ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      1 ≤ padicValNat 2 n → n ≤ F (n.primeFactors.erase 2).card := by
  have hbdd : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k + 1 → n ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (k + 1)).bddAbove
    exact ⟨B, fun n hn => hB hn⟩
  choose F hF using hbdd
  refine ⟨F, fun n hn ha1 => ?_⟩
  have h2dvd : 2 ∣ n :=
    (pow_dvd_pow 2 ha1).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  exact hF (n.primeFactors.erase 2).card n ⟨hn, (Finset.card_erase_add_one h2mem).symm⟩

end ScratchR1H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := ScratchR1H2R2H1.bound_by_odd_primeFactors_card
