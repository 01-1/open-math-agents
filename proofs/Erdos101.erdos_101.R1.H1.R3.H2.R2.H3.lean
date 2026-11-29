import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

/-!
# Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H3

Only finitely many slopes are bad: for `p, q ∈ S` with `p 1 ≠ q 1`, the equation `p 0 + t p 1 = q 0 + t q 1` forces `t = (q 0 - p 0) / (p 1 - q 1)`. Pick `t` outside this finite set; then equality forces `p 1 = q 1`, hence `p 0 = q 0` and `p = q`.
-/

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2
-- Credit: @SulkBash

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H3 := by
  intro S
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  refine ⟨t, fun p hp q hq h => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    dsimp only
    rw [div_eq_iff hne]
    linarith
