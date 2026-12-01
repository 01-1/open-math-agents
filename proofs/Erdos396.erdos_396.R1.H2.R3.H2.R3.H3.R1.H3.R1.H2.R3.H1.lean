import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3

/-!
# `padicValNat` agrees with the factorial exponent

For a prime `p`, the exponent of `p` in `m.factorization` is exactly `padicValNat p m`;
this is the defining equation `Nat.factorization_def`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3.H1 := by
  intro p m hp
  exact (Nat.factorization_def m hp).symm
