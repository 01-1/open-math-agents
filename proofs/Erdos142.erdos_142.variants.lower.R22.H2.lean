import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22
/-!
# The length-two extremal bound
A set with no two distinct elements already contains a two-term arithmetic
progression: the pair `x < y` is the progression `x, y` with difference `y - x`.
So the extremal length-two value is at most one, and the empty set shows it is
at least zero.
The same argument appears in `lower.R4.H2`, which this file duplicates because
the split `lower.R22` states the bound as its own hypothesis.
-/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H2 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))
