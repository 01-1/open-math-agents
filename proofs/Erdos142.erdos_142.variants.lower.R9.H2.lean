import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R9.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R9
-- Credit: @futurum-dev

/-! r k N is the supremum of the cardinalities of the k-AP-free subsets of [1, N]. For N <= M every such subset is
also a subset of [1, M], the empty set shows that the first family is nonempty and cardinalities in the second
family are bounded by M, so the supremum is monotone. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  intro k hk N M hNM
  show Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k M
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨M, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst he
    have hk0 : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 0 < k)
    exact (Set.not_isAPOfLength_empty hk0 hAP).elim
  · rintro _ ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hNM), hfree, rfl⟩
