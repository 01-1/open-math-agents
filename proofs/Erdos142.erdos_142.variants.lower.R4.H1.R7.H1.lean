import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7

-- Credit: @Haruzame0
-- Truncate the longer progression before comparing the families in the two suprema.

private lemma free_succ {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (free : S.IsAPOfLengthFree k) : S.IsAPOfLengthFree (↑(k + 1 : ℕ)) := by
  rintro T hTS ⟨a, d, hc, hT⟩
  exfalso
  have hd : 0 < d := by
    by_contra! h
    have hs : T ⊆ {a} := by
      rw [hT, Nat.eq_zero_of_le_zero h]
      rintro _ ⟨i, -, rfl⟩
      simp
    have small := Set.encard_le_encard hs
    rw [← ENat.card_coe_set_eq T, hc] at small
    have : k + 1 ≤ 1 := by
      have : (↑(k + 1 : ℕ) : ℕ∞) ≤ 1 := by simpa using small
      exact_mod_cast this
    omega
  let P := (Finset.range k).image (fun i => a + i * d)
  have hsub : (P : Set ℕ) ⊆ T := by
    rw [hT]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨i, by exact_mod_cast ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self k)), by simp⟩
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hP : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simp [P, Finset.card_image_of_injective _ hinj]
    · ext x
      simp [P]
  have small := free _ (hsub.trans hTS) hP
  have : k ≤ 1 := by exact_mod_cast small
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H1 := by
  intro k N hk
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup'
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · rintro _ ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS, free_succ hk hfree, rfl⟩
