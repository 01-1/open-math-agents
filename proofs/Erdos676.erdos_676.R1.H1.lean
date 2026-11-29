import OMAReductions.R_Erdos676_erdos_676_R1

-- Credit: @Oceanswave
/-! Unconditional `p ∈ {2, 3, 5}` residue-class resolution and `representation_iff_mod` bridge
(`Erdos676.erdos_676.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos676_erdos_676_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [eventually_atTop]
  refine ⟨max N 25, fun n hn => ?_⟩
  rw [Erdos676.representation_iff_mod]
  have hnN : N ≤ n := (le_max_left N 25).trans hn
  have hn25 : 25 ≤ n := (le_max_right N 25).trans hn
  by_cases h4 : n % 4 < 2
  · exact ⟨2, by decide, by omega, h4⟩
  · by_cases h9 : n % 9 < 3
    · exact ⟨3, by decide, by omega, h9⟩
    · by_cases h25 : n % 25 < 5
      · exact ⟨5, by decide, by omega, h25⟩
      · obtain ⟨p, hp, _, hp2, hmod⟩ := hN n hnN (by omega) (by omega) (by omega)
        exact ⟨p, hp, hp2, hmod⟩
