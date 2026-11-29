import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H2 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))
