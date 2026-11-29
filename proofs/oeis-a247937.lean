import OMAStatements.S_oeis_a247937

/-!
The statement of A247937 as formalized is false: the parameter `A = 0` is allowed
(`0` is not congruent to `3` modulo `6`). Then `u 0 m` is `0` for even `m` and `1` for odd `m`,
so for `n = 3` the number `u 0 m + u 0 3` is `1` or `2`, which no `m + 3 ≥ 4` divides.
The set is therefore empty, not infinite.
-/

namespace OMA.A247937

open OMA.S_oeis_a247937

lemma u_zero_step (m : ℕ) : u 0 (m + 2) = u 0 m := by
  simp [u]

lemma u_zero_range : ∀ m : ℕ, (u 0 m = 0 ∨ u 0 m = 1) ∧ (u 0 (m + 1) = 0 ∨ u 0 (m + 1) = 1)
  | 0 => by simp [u]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := u_zero_range m
    exact ⟨h2, by rw [u_zero_step]; exact h1⟩

lemma u_zero_three : u 0 3 = 1 := by
  simp [u]

end OMA.A247937

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247937.main) := by
  intro h
  have h1 := h 0 (by decide) 3 (by norm_num)
  obtain ⟨m, hm, hd⟩ := h1.nonempty
  rw [OMA.A247937.u_zero_three] at hd
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  rcases (OMA.A247937.u_zero_range m).1 with h0 | h2
  · rw [h0] at hd
    have := Int.le_of_dvd (by norm_num) hd
    push_cast at this
    omega
  · rw [h2] at hd
    have := Int.le_of_dvd (by norm_num) hd
    push_cast at this
    omega
