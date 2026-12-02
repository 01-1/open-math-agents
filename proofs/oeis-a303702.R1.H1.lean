import OMAReductions.R_oeis_a303702_R1

-- Step oeis-a303702.R1.H1: hypothesis H1 of reduction oeis-a303702.R1
-- Credit: @prathameshnium (first proof); shorter proof: p = 2n - 2^k - 3^m is forced, and fourteen exponent pairs (k, m)
-- cover every n in 2..1001.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a303702_R1.H1 := by
  intro n _ _
  suffices ∃ x ∈ [(0, 0), (1, 0), (1, 1), (1, 2), (1, 5), (2, 1), (2, 2), (2, 3), (3, 0), (4, 4),
      (4, 6), (5, 2), (8, 0), (8, 2)], 2 ^ x.1 + 3 ^ x.2 < 2 * n ∧ (2 * n - 2 ^ x.1 - 3 ^ x.2).Prime by
    obtain ⟨⟨k, m⟩, -, h, hp⟩ := this
    exact ⟨_, k, m, hp, by dsimp only at h ⊢; omega⟩
  interval_cases n <;> norm_num
