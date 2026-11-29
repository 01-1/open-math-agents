import OMAReductions.R_Constant6a_c6a_eq_half_R1

-- The two-set family bounds the supremum because neither membership frequency exceeds one half.
theorem OMA.solution : OMA.R_Constant6a_c6a_eq_half_R1.H1 := by
  refine csSup_le ⟨0, fun _ _ _ => ⟨0, by simp⟩⟩ ?_
  intro c hc
  obtain ⟨i, hi⟩ := hc ({∅, {0}} : Finset (Finset ℕ)) (by decide) (by decide)
  by_cases h : i = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, h] at hi <;> linarith
