import OMAReductions.R_oeis_a146126_R1

/-!
Split the six finite board counts in the existing A146126 reduction into
separate kernel-checking workloads. The source definition and values are
unchanged. The original reduction is due to @Mapika.
-/

namespace OMA.R_oeis_a146126_R1_H1_R1

open OMA.S_oeis_a146126

def H1 : Prop := a 7 = 43201

def H2 : Prop := a 8 = 125064

def H3 : Prop := a 9 = 290427

def H4 : Prop := ∀ n : Nat, 10 ≤ n → n ≤ 12 →
  a n = ([583948, 1060251, 1783944] : List Nat).getD (n - 10) 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a146126_R1.H1 := by
  intro h7 h8 h9 hmore n hn hu
  interval_cases n
  · exact h7
  · exact h8
  · exact h9
  · exact hmore 10 (by decide) (by decide)
  · exact hmore 11 (by decide) (by decide)
  · exact hmore 12 (by decide) (by decide)

end OMA.R_oeis_a146126_R1_H1_R1
