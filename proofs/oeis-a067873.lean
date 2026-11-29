import OMAStatements.S_oeis_a067873

/-!
For x = 170, E = 170² - 1 = 3² · 13² · 19 has just two prime factors
beyond its distinct factors. Two distinct square divisors already give
two Pell parameters. More generally, two such parameters always force
at least two excess prime factors, so the corrected lower bound is sharp.
-/

namespace MultiplePell

open OMA.S_oeis_a067873

theorem witness : InA067873 170 := by
  exact ⟨by decide, 3211, 171, 3, 13, by decide⟩

theorem excess_at_witness : bigOmega (170^2-1) - littleOmega (170^2-1) = 2 := by
  have f : Nat.primeFactorsList 28899 = [3, 3, 13, 13, 19] := by simp
  change (28899 : ℕ).primeFactorsList.length - (28899 : ℕ).primeFactorsList.toFinset.card = 2
  rw [f]
  decide

end MultiplePell

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a067873.main) := by
  intro claim
  have h := claim 170 MultiplePell.witness (by decide)
  rw [MultiplePell.excess_at_witness] at h
  omega
