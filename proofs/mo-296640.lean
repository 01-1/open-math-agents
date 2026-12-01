import OMAStatements.S_mo_296640

open MeasureTheory OMA.S_mo_296640

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296640.main) := by
  intro h
  let f : Finset (Fin 1) → ℝ := fun I => if I = ∅ then 1 else 0
  have hf : IsDistribution 1 f := by
    refine ⟨fun I => by dsimp [f]; split_ifs <;> norm_num, ?_⟩
    simp [f]
  obtain ⟨g, _, _, hint, hval⟩ := h 1 Nat.one_pos f hf
  have hsub : ∀ x y : Δ 1, x = y := by
    intro x y
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hx : x 0 = 1 := by simpa using x.2.2
    have hy : y 0 = 1 := by simpa using y.2.2
    rw [hx, hy]
  have hzero : ∀ x : Δ 1, g x = 0 := by
    intro x
    have hne : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
    rw [hsub x (center 1 {0} hne), hval {0} hne]
    simp [f]
  have h0 : (∫ x, g x ∂simplexVolume 1) = 0 := by
    simp [hzero]
  linarith
