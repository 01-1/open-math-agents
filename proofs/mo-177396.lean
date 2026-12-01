import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra hz
    push_neg at hz
    have ht : Filter.Tendsto (fun n : ℕ => ‖z‖ ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hz
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop C).exists
    have := hC n
    rw [norm_pow] at this
    linarith
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
