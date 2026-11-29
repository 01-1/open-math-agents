import OMAReductions.R_Erdos142_erdos_142_variants_lower_R21
import Mathlib

namespace OMA.RTwo

theorem card_le_one_of_free {S : Finset ℕ} (h : (S : Set ℕ).IsAPOfLengthFree 2) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have key : ∀ u v : ℕ, u ∈ S → v ∈ S → u < v → False := by
    intro u v hu hv huv
    have hsub : ({u, v} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
    have h2 := h _ hsub (Nat.isAPOfLength_pair huv)
    have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
    omega
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key a b ha hb h1
  · exact key b a hb ha h1

theorem r_two_le_one (N : ℕ) : Set.IsAPOfLengthFree.maxCard 2 N ≤ 1 := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨U, -, hfree, rfl⟩
  exact card_le_one_of_free hfree

end OMA.RTwo

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R21.H3 := by
  intro N
  exact OMA.RTwo.r_two_le_one N
