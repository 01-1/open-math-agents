import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R4
import Mathlib

/-!
# Step `H2` of the reduction `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R4`

The negation of Euclid's theorem (arbitrarily large primes, `Nat.exists_infinite_primes`)
is impossible, so this branch of the case split is vacuous.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R4.H2 := by
  intro hnot
  have heuclid : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
    intro k
    obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
    exact ⟨p, by omega, hp⟩
  exact False.elim (hnot heuclid)
