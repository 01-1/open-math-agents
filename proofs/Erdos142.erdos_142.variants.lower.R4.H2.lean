import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

/-!
# Step H2 of the reduction Erdos142.erdos_142.variants.lower.R4

Any two distinct naturals form a two-term arithmetic progression, so a set free of
two-term progressions has at most one element. Hence every admissible subset of the
interval has cardinality at most one, and so does the supremum.
-/

namespace OMA.Helpers

theorem e142r4_card_le_one_of_free2 (S : Finset ℕ)
    (hfree : (S : Set ℕ).IsAPOfLengthFree ((2 : ℕ) : ℕ∞)) : S.card ≤ 1 := by
  by_contra hcard
  push_neg at hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hsub : ∀ x y : ℕ, x ∈ S → y ∈ S → ({x, y} : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x y hx hy z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have h21 := hfree {a, b} (hsub a b ha hb) (Nat.isAPOfLength_pair hlt)
    norm_num at h21
  · have h21 := hfree {b, a} (hsub b a hb ha) (Nat.isAPOfLength_pair hlt)
    norm_num at h21

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := by
  intro N
  show Set.IsAPOfLengthFree.maxCard 2 N ≤ 1
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, -, hfree, rfl⟩
  exact OMA.Helpers.e142r4_card_le_one_of_free2 S hfree
-- Re-run after the statement or reduction merged upstream.
