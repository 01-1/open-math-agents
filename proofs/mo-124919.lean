import OMAStatements.S_mo_124919

open OMA.S_mo_124919

theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C hcol
  have hCAB : ¬ Collinear ℝ ({C, A, B} : Set V) := by
    rwa [show ({C, A, B} : Set V) = {A, B, C} by grind]
  have hBAC : ¬ Collinear ℝ ({B, A, C} : Set V) := by
    rwa [show ({B, A, C} : Set V) = {A, B, C} by grind]
  have hCBA : ¬ Collinear ℝ ({C, B, A} : Set V) := by
    rwa [show ({C, B, A} : Set V) = {A, B, C} by grind]
  have hBCA : ¬ Collinear ℝ ({B, C, A} : Set V) := by
    rwa [show ({B, C, A} : Set V) = {A, B, C} by grind]
  constructor
  · rintro ⟨hB, hC⟩
    refine ⟨?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm A B C, EuclideanGeometry.angle_comm B A C] at hB
      simpa [dist_comm] using (EuclideanGeometry.angle_le_iff_dist_le hCAB).mp hB
    · rw [EuclideanGeometry.angle_comm A C B] at hC
      simpa [dist_comm] using (EuclideanGeometry.angle_le_iff_dist_le hBAC).mp hC
  · rintro ⟨hB, hC⟩
    refine ⟨?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm B A C, EuclideanGeometry.angle_comm A B C] at hB
      simpa [dist_comm] using (EuclideanGeometry.angle_le_iff_dist_le hCBA).mp hB
    · rw [EuclideanGeometry.angle_comm A C B] at hC
      simpa [dist_comm] using (EuclideanGeometry.angle_le_iff_dist_le hBCA).mp hC
