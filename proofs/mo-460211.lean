import OMAStatements.S_mo_460211

open OMA.S_mo_460211

private lemma sum_fin10 (f : Fin 10 → ℕ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  change ∑ i ∈ (Finset.univ : Finset (Fin 10)), f i = _
  rw [huniv]
  simp [add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  let σ : Fin 10 ≃ Fin 10 := Fin.revPerm.trans (Tuple.sort blue)
  have hanti : ∀ i j : Fin 10, i ≤ j → blue (σ j) ≤ blue (σ i) := fun i j hij =>
    Tuple.monotone_sort blue (Fin.rev_le_rev.mpr hij)
  let r : Fin 10 → ℕ := fun i => red (σ i)
  let b : Fin 10 → ℕ := fun i => blue (σ i)
  let A1 : Finset (Fin 10) := {1, 2, 3}
  let A2 : Finset (Fin 10) := {4, 5, 6}
  let A3 : Finset (Fin 10) := {7, 8, 9}
  obtain ⟨u1, hu1, hmax1⟩ := A1.exists_max_image r ⟨1, by simp [A1]⟩
  obtain ⟨u2, hu2, hmax2⟩ := A2.exists_max_image r ⟨4, by simp [A2]⟩
  obtain ⟨u3, hu3, hmax3⟩ := A3.exists_max_image r ⟨7, by simp [A3]⟩
  have hu1_range : u1 = 1 ∨ u1 = 2 ∨ u1 = 3 := by simpa [A1] using hu1
  have hu2_range : u2 = 4 ∨ u2 = 5 ∨ u2 = 6 := by simpa [A2] using hu2
  have hu3_range : u3 = 7 ∨ u3 = 8 ∨ u3 = 9 := by simpa [A3] using hu3
  have h01 : (0 : Fin 10) ≠ u1 := by rcases hu1_range with rfl | rfl | rfl <;> decide
  have h02 : (0 : Fin 10) ≠ u2 := by rcases hu2_range with rfl | rfl | rfl <;> decide
  have h03 : (0 : Fin 10) ≠ u3 := by rcases hu3_range with rfl | rfl | rfl <;> decide
  have h12 : u1 ≠ u2 := by
    rcases hu1_range with rfl | rfl | rfl <;> rcases hu2_range with rfl | rfl | rfl <;> decide
  have h13 : u1 ≠ u3 := by
    rcases hu1_range with rfl | rfl | rfl <;> rcases hu3_range with rfl | rfl | rfl <;> decide
  have h23 : u2 ≠ u3 := by
    rcases hu2_range with rfl | rfl | rfl <;> rcases hu3_range with rfl | rfl | rfl <;> decide
  let T : Finset (Fin 10) := {0, u1, u2, u3}
  have hTcard : T.card = 4 := by
    simp [T, h01, h02, h03, h12, h13, h23]
  refine ⟨T.image σ, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ σ.injective, hTcard]
  · rw [← Equiv.sum_comp σ red, Finset.sum_image (fun x _ y _ h => σ.injective h)]
    have hsumT : ∑ i ∈ T, r i = r 0 + r u1 + r u2 + r u3 := by
      simp [T, h01, h02, h03, h12, h13, h23, add_assoc]
    have h1a : r 1 ≤ r u1 := hmax1 1 (by simp [A1])
    have h1b : r 2 ≤ r u1 := hmax1 2 (by simp [A1])
    have h1c : r 3 ≤ r u1 := hmax1 3 (by simp [A1])
    have h2a : r 4 ≤ r u2 := hmax2 4 (by simp [A2])
    have h2b : r 5 ≤ r u2 := hmax2 5 (by simp [A2])
    have h2c : r 6 ≤ r u2 := hmax2 6 (by simp [A2])
    have h3a : r 7 ≤ r u3 := hmax3 7 (by simp [A3])
    have h3b : r 8 ≤ r u3 := hmax3 8 (by simp [A3])
    have h3c : r 9 ≤ r u3 := hmax3 9 (by simp [A3])
    change ∑ i : Fin 10, r i ≤ 3 * ∑ i ∈ T, r i
    rw [sum_fin10 r, hsumT]
    omega
  · rw [← Equiv.sum_comp σ blue, Finset.sum_image (fun x _ y _ h => σ.injective h)]
    have hsumT : ∑ i ∈ T, b i = b 0 + b u1 + b u2 + b u3 := by
      simp [T, h01, h02, h03, h12, h13, h23, add_assoc]
    have hb01 : b 1 ≤ b 0 := hanti 0 1 (by decide)
    have hb02 : b 2 ≤ b 0 := hanti 0 2 (by decide)
    have hb34 : b 4 ≤ b 3 := hanti 3 4 (by decide)
    have hb35 : b 5 ≤ b 3 := hanti 3 5 (by decide)
    have hb67 : b 7 ≤ b 6 := hanti 6 7 (by decide)
    have hb68 : b 8 ≤ b 6 := hanti 6 8 (by decide)
    have hbu1 : b 3 ≤ b u1 := hanti u1 3 (by rcases hu1_range with rfl | rfl | rfl <;> decide)
    have hbu2 : b 6 ≤ b u2 := hanti u2 6 (by rcases hu2_range with rfl | rfl | rfl <;> decide)
    have hbu3 : b 9 ≤ b u3 := hanti u3 9 (by rcases hu3_range with rfl | rfl | rfl <;> decide)
    change ∑ i : Fin 10, b i ≤ 3 * ∑ i ∈ T, b i
    rw [sum_fin10 b, hsumT]
    omega
