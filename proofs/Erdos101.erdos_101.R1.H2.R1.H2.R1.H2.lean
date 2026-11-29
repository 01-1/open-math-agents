import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1

open EuclideanGeometry

-- The exclusion quantifies over all affine subspaces, including the whole plane.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H2 := by
  intro r α β γ f g k hr
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ excluded _
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hm : r / 2 ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hne : (!₂[0, α 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[r/2, α (r/2)] := by
    intro he
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he
    change 0 = r / 2 at hx
    linarith
  exact False.elim (excluded ⊤ _ _ !₂[0, β 0] hne (by simp) (by simp) (by simp)
    0 h0 (r/2) hm 0 h0 (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
