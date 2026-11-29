import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R2.H3 := by
  intro n hn hp
  have hsub : Erdos1052.properUnitaryDivisors n ⊆ {1} := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdlt⟩ := Finset.mem_Ico.mp hd'.1
    rcases hp.eq_one_or_self_of_dvd d hd'.2.1 with rfl | rfl
    · exact Finset.mem_singleton_self 1
    · omega
  have hle : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset hsub
  simp only [Finset.sum_singleton] at hle
  have hsum := hn.1
  have hp2 := hp.two_le
  omega
