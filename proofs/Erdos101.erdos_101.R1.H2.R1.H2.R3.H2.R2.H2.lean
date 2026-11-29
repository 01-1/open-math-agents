import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2.H2
-- Credit: @josephcsoti

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro S
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  refine ⟨t, fun p hp q hq h => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    rw [Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have h2 : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    show (q 0 - p 0) / (p 1 - q 1) = t
    rw [div_eq_iff h2]
    linarith
