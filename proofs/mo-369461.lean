import OMAStatements.S_mo_369461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369461.main := by
  intro E n path b hstart cost hnonneg q hmin hfeasible
  have bound : ∀ e, path ⟨1, zero_le_one, le_rfl⟩ e = b → ∀ L : ℝ, 0 < L →
      cost (q L) ≤ cost e ∧
      ‖path ⟨1, zero_le_one, le_rfl⟩ (q L) - b‖ ^ 2 ≤ cost e / L := by
    intro e he L hL
    have hc := (hmin L hL) (show e ∈ Set.univ from Set.mem_univ e)
    change cost (q L) + L * ‖path ⟨1, zero_le_one, le_rfl⟩ (q L) - b‖ ^ 2 ≤
      cost e + L * ‖path ⟨1, zero_le_one, le_rfl⟩ e - b‖ ^ 2 at hc
    simp [he] at hc
    constructor
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg hL.le (sq_nonneg _))) hc
    · apply (le_div_iff₀ hL).2
      rw [mul_comm]
      exact le_trans (le_add_of_nonneg_left (hnonneg _)) hc
  refine ⟨bound, ?_⟩
  obtain ⟨e, he⟩ := hfeasible
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hs : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine ⟨cost e / ε ^ 2 + 1, ?_⟩
  intro L hL
  have hp : 0 < L := by
    have := div_nonneg (hnonneg e) hs.le
    linarith
  have hl : cost e / L < ε ^ 2 := by
    apply (div_lt_iff₀ hp).2
    have hh : cost e / ε ^ 2 < L := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hs).1 hh
  have hb := lt_of_le_of_lt (bound e he L hp).2 hl
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (path ⟨1, zero_le_one, le_rfl⟩ (q L) - b)]
