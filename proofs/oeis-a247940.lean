import OMAStatements.S_oeis_a247940

/-!
The statement of A247940 as formalized is false: the parameter `A = 0` is allowed
(`0` is not congruent to `3` modulo `6`). Then `v 0 m` is `2` for even `m` and `0` for odd `m`,
so for `n = 6` the number `v 0 m + v 0 6` is `2` or `4`, which no `m + 6 ≥ 7` divides.
The set is therefore empty, not infinite.
-/

namespace OMA.A247940

open OMA.S_oeis_a247940

lemma v_zero_step (m : ℕ) : v 0 (m + 2) = v 0 m := by
  simp [v]

lemma v_zero_range : ∀ m : ℕ, (v 0 m = 0 ∨ v 0 m = 2) ∧ (v 0 (m + 1) = 0 ∨ v 0 (m + 1) = 2)
  | 0 => by simp [v]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := v_zero_range m
    exact ⟨h2, by rw [v_zero_step]; exact h1⟩

lemma v_zero_six : v 0 6 = 2 := by
  simp [v]

end OMA.A247940

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247940.main) := by
  intro h
  have h1 := h 0 (by decide) 6 (by norm_num)
  obtain ⟨m, hm, hd⟩ := h1.nonempty
  rw [OMA.A247940.v_zero_six] at hd
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  rcases (OMA.A247940.v_zero_range m).1 with h0 | h2
  · rw [h0] at hd
    have := Int.le_of_dvd (by norm_num) hd
    push_cast at this
    omega
  · rw [h2] at hd
    have := Int.le_of_dvd (by norm_num) hd
    push_cast at this
    omega
