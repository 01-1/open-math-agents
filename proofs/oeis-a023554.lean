import OMAStatements.S_oeis_a023554

open OMA.S_oeis_a023554 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a023554.main := by
  have h : ∀ n, a (n + 2) = a (n + 1) + a n + 2 * n + 7 := by
    intro n
    simp only [a, sum_range_succ]
    rw [show ∑ k ∈ range n, ((k : ℤ) + 3) * (Nat.fib (n + 2 - k + 1) : ℤ) =
        ∑ k ∈ range n, (((k : ℤ) + 3) * (Nat.fib (n + 1 - k + 1) : ℤ) +
          ((k : ℤ) + 3) * (Nat.fib (n - k + 1) : ℤ)) from sum_congr rfl fun k hk => by
        rw [show n + 2 - k + 1 = n - k + 1 + 2 by simp at hk; omega,
          show n + 1 - k + 1 = n - k + 1 + 1 by simp at hk; omega, Nat.fib_add_two]
        push_cast; ring, sum_add_distrib]
    simp [show n + 2 - n = 2 by omega, show n + 1 - n = 1 by omega, Nat.fib_add_two]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [a, A022308, Nat.fib_add_two]
    · simp [a, A022308, sum_range_succ, Nat.fib_add_two]
    · have := h (n + 1)
      have : A022308 (n + 6) = A022308 (n + 5) + A022308 (n + 4) + 1 := rfl
      have := ih n (by omega)
      have := ih (n + 1) (by omega)
      simp only [add_assoc, Nat.reduceAdd] at *
      push_cast at *
      linarith
