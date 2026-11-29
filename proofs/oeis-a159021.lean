import OMAStatements.S_oeis_a159021

-- Problem: OEIS A159021, Librandi's conjecture: the square terms are (7*2^k)^2
-- Statement: statements/oeis-a159021.lean (declaration OMA.S_oeis_a159021.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. The terms a(0..6) are 19, 23, 27, 32, 37, 43, 49, and only 49 = 7^2 is a square.
-- From a(7) = 56 on, with M = 7*2^k, each term is m^2 + 2M - m or m^2 + 2M for some m with
-- M <= m <= 2M: the step from m^2 + 2M - m adds m and gives m^2 + 2M, and the step from
-- m^2 + 2M adds m and gives (m+1)^2 + 2M - (m+1). At m = 2M the term is the square (2M)^2 and
-- the same pattern starts again with 2M in the place of M. A term m^2 + r with 0 < r <= 2m is
-- not a square, so the square terms are the numbers (2M)^2 = (7*2^(k+1))^2.

open OMA.S_oeis_a159021 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159021.main := by
  have key : ∀ j, ∃ k m : ℕ, 7 * 2 ^ k ≤ m ∧ m ≤ 2 * (7 * 2 ^ k) ∧
      (a (7 + j) + m = m * m + 2 * (7 * 2 ^ k) ∨
        m < 2 * (7 * 2 ^ k) ∧ a (7 + j) = m * m + 2 * (7 * 2 ^ k)) := by
    intro j
    induction j with
    | zero => exact ⟨0, 7, by norm_num, by norm_num, .inl (by decide +kernel)⟩
    | succ j ih =>
      obtain ⟨k, m, h1, h2, h3⟩ := ih
      have hs : Nat.sqrt (a (7 + j)) = m := by
        rw [show a (7 + j) = m * m + (a (7 + j) - m * m) by omega]
        exact Nat.sqrt_add_eq _ (by omega)
      have e : a (7 + (j + 1)) = a (7 + j) + Nat.sqrt (a (7 + j)) := rfl
      have p : 7 * 2 ^ (k + 1) = 2 * (7 * 2 ^ k) := by ring
      rw [e, hs]
      by_cases hm : m = 2 * (7 * 2 ^ k)
      · exact ⟨k + 1, m, by omega, by omega, .inl (by omega)⟩
      · rcases h3 with h3 | ⟨h3, h4⟩
        · exact ⟨k, m, h1, h2, .inr ⟨by omega, by omega⟩⟩
        · exact ⟨k, m + 1, by omega, by omega, .inl (by nlinarith)⟩
  have small : ∀ n < 6, ¬IsSquare (a n) := by decide +kernel
  intro n ⟨t, ht⟩
  rcases lt_or_ge n 7 with hn | hn
  · rcases (by omega : n < 6 ∨ n = 6) with h | rfl
    · exact absurd ⟨t, ht⟩ (small n h)
    · exact ⟨0, by decide +kernel⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨k, m, h1, h2, h3⟩ := key j
    by_cases hm : m = 2 * (7 * 2 ^ k)
    · have hx : a (7 + j) = m * m := by omega
      exact ⟨k + 1, by rw [hx, hm]; ring⟩
    · have hp : 0 < 7 * 2 ^ k := by positivity
      have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      have a1 : m * m < t * t := by omega
      have a2 : t * t < (m + 1) * (m + 1) := by omega
      have b1 : m < t := by first | exact Nat.mul_self_lt_mul_self_iff.mp a1 | nlinarith
      have b2 : t < m + 1 := by first | exact Nat.mul_self_lt_mul_self_iff.mp a2 | nlinarith
      omega
