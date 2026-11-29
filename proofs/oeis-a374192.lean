import OMAStatements.S_oeis_a374192

-- Credit: @anthill24

open OMA.S_oeis_a374192

theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := by
  have r : ∀ {n}, ReachesCycle (step n) → ReachesCycle n := fun ⟨k, hk⟩ => ⟨k + 1, hk⟩
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro hn
  rcases lt_or_ge n 4 with h | h
  interval_cases n
  all_goals repeat' first | exact ⟨0, .inl rfl⟩ | exact ⟨0, .inr rfl⟩ | exact ih _ (by omega) (by omega) | (apply r; unfold step; split_ifs)
