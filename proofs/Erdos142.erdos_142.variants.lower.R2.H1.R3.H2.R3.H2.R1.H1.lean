import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1
import Mathlib

/-!
# Monotonicity of the extremal progression-free function in the length

The first `k` terms of a non-trivial `k'`-term progression form a non-trivial `k`-term
progression, so a `k`-progression-free set is `k'`-progression-free whenever `2 ≤ k ≤ k'`.
Taking suprema over subsets of `[1, N]` gives `r k N ≤ r k' N`.
-/

namespace OMA.Helpers

/-- A set free of `k`-term progressions is free of `k'`-term progressions for `2 ≤ k ≤ k'`. -/
lemma e142h2r1_free_mono {k k' : ℕ} (hk : 2 ≤ k) (hkk' : k ≤ k') {s : Set ℕ}
    (hs : s.IsAPOfLengthFree k) : s.IsAPOfLengthFree k' := by
  classical
  intro t ht hap
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hmem : ∀ n : ℕ, n < k' → a + n * d ∈ t := by
    intro n hn
    rw [heq]
    exact ⟨n, by exact_mod_cast hn, by simp⟩
  by_cases hd : d = 0
  · subst hd
    have hsub : t ⊆ {a} := by
      intro x hx
      rw [heq] at hx
      obtain ⟨n, _, rfl⟩ := hx
      simp
    have hle : t.encard ≤ ({a} : Set ℕ).encard := Set.encard_le_encard hsub
    rw [Set.encard_singleton] at hle
    have hk'1 : ((k' : ℕ) : ℕ∞) ≤ 1 := by
      have h2 : t.encard = (k' : ℕ∞) := hcard
      rw [h2] at hle
      exact hle
    have : k' ≤ 1 := by exact_mod_cast hk'1
    omega
  · let T : Finset ℕ := (Finset.range k).image fun i => a + i * d
    have hinj : Function.Injective fun i : ℕ => a + i * d := by
      intro x y hxy
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel hxy)
    have hTcard : T.card = k := by
      simp [T, Finset.card_image_of_injective _ hinj]
    have hTsub : (T : Set ℕ) ⊆ s := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ht (hmem i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkk'))
    have hTap : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a, d, by simp [hTcard], ?_⟩
      ext x
      simp [T]
    have hk1 : ((k : ℕ) : ℕ∞) ≤ 1 := hs _ hTsub hTap
    have : k ≤ 1 := by exact_mod_cast hk1
    omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1.H1 := by
  intro k k' N hk hkk'
  show Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k' N
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, OMA.Helpers.e142h2r1_free_mono hk hkk' hfree, rfl⟩
-- Re-run after the statement or reduction merged upstream.
