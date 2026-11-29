import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2
-- Credit: @t1c1
-- Pigeonhole: split W by whether the two second coordinates agree; one part has m1 elements or the other has m2.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1
  classical
  intro m₁ m₂ W h
  have hAsub : W.filter (fun v => (v.1 1 : ℝ) = v.2 1) ⊆ W := Finset.filter_subset _ _
  have hsplit := Finset.card_sdiff_add_card_eq_card hAsub
  by_cases hA : m₁ ≤ (W.filter (fun v => (v.1 1 : ℝ) = v.2 1)).card
  · obtain ⟨W', hsub, hcard⟩ := Finset.exists_subset_card_eq hA
    exact Or.inl ⟨W', hsub.trans hAsub, hcard,
      fun v hv => (Finset.mem_filter.mp (hsub hv)).2⟩
  · have hB : m₂ ≤ (W \ W.filter (fun v => (v.1 1 : ℝ) = v.2 1)).card := by omega
    obtain ⟨W', hsub, hcard⟩ := Finset.exists_subset_card_eq hB
    refine Or.inr ⟨W', hsub.trans Finset.sdiff_subset, hcard, fun v hv hEq => ?_⟩
    have hmem := Finset.mem_sdiff.mp (hsub hv)
    exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hEq⟩)
