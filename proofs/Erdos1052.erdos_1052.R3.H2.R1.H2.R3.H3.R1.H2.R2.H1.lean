import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib



open Finset

namespace LB2k1052

theorem cop : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _

end LB2k1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2.H1 :=
  LB2k1052.cop
