import OMAStatements.S_oeis_a237188
import Mathlib

/-! Small `p` are checked directly. For `p ≥ 8` all six numbers exceed 7, so none is divisible
by 2, 3, 5 or 7, which pins `p` modulo 210. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a237188.main := by
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩ h
  have r {n} (hn : n.Prime) (h : 7 < n) : n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;>
      have := hn.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h') <;> omega
  rcases Nat.lt_or_ge p 8 with hp | hp
  · interval_cases p <;> norm_num at *
  have := r h1 (by omega); have := r h2 (by omega); have := r h3 (by omega)
  have := r h4 (by omega); have := r h5 (by omega); have := r h6 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, p % 210 = k := ⟨_, rfl⟩
  have : k < 210 := by omega
  interval_cases k <;> omega
