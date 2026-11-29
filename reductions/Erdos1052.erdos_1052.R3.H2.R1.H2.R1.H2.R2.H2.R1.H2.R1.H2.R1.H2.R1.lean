import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
The known fifth unitary perfect number, found by Charles R. Wall, has twelve
distinct prime divisors. We isolate the assertion that it is the unique
unitary perfect number with that support size. Its binary exponent is 18.
The remaining odd and even support sizes start at eleven and fourteen.
The parity distinction is relevant to the unitary divisor product: when
3 and 5 both occur simply, the support size is odd (Denyven, PR 73186,
specializing adammcarter's PR 15968). The parent reduction is by proxical.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-- Wall's fifth number is the only possible number with twelve prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 12 →
    n = 146361946186458562560000

/-- The binary exponent is bounded for odd support sizes starting at eleven. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    11 ≤ n.primeFactors.card → Odd n.primeFactors.card → padicValNat 2 n ≤ B

/-- The binary exponent is bounded for even support sizes starting at fourteen. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    14 ≤ n.primeFactors.card → Even n.primeFactors.card → padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  rintro twelve ⟨bo, oddBound⟩ ⟨be, evenBound⟩
  refine ⟨max 18 (max bo be), fun n hn hsize => ?_⟩
  by_cases h : n.primeFactors.card = 12
  · rw [twelve n hn h]
    have v : padicValNat 2 146361946186458562560000 = 18 := by decide +kernel
    rw [v]
    exact le_max_left _ _
  · rcases Nat.even_or_odd n.primeFactors.card with he | ho
    · obtain ⟨k, hk⟩ := he
      exact (evenBound n hn (by omega) ⟨k, hk⟩).trans
        ((le_max_right bo be).trans (le_max_right 18 _))
    · exact (oddBound n hn hsize ho).trans
        ((le_max_left bo be).trans (le_max_right 18 _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
