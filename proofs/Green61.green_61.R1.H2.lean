import OMAReductions.R_Green61_green_61_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Green61_green_61_R1.H2 := by
  intro n hn A hcover
  have hsquare : 1 ∈ (Finset.Icc 1 n).image (fun x : ℕ => x ^ 2) :=
    Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simp⟩
  obtain ⟨a, ha, b, _, _⟩ := Finset.mem_add.mp (hcover hsquare)
  exact_mod_cast Finset.card_pos.mpr (show A.Nonempty from ⟨a, ha⟩)
