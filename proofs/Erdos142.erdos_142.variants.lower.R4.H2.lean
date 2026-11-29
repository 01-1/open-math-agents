import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

/-! Uses the pair argument in lower.R2.card_bound_two and @Mapika's supremum
step in #39906. Antisymmetry applies the same order obstruction both ways. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))
