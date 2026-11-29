import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2
-- Credit: @jaredwilder
-- H1 := ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H1 := by
  intro k
  refine (Set.Finite.biUnion (s := (↑(Finset.range (k+1)) : Set ℕ)) (Finset.range (k+1)).finite_toSet
    (fun i _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors i)).subset ?_
  intro n hn
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, by simpa using (Nat.lt_succ_of_le hn.2), hn.1, rfl⟩
