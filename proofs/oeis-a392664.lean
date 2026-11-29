import OMAStatements.S_oeis_a392664

-- Problem: A392664: Triangle read by rows: T(n,k) (1 <= k <= n) given by T(n,1) = T(n,n) = 1, otherwise T(n,k) = (m*n-m*k+1)*T(n-1,k-1) + (m*k-m+1)*T(n-1,k), where m = -3.
-- Upstream: formal-conjectures statements/oeis-a392664.lean:0 (declaration OMA.S_oeis_a392664.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: both coefficients 1-3(n-k) and 4-3k are negative for 1 < k < n. So, by induction,
-- every row with n even is nonnegative and every row with n odd is nonpositive inside
-- (2 <= k <= n-1): an odd row is a negative combination of a nonnegative row, and an inner entry
-- 3 <= k <= n-2 of an even row is a negative combination of two inner entries of an odd row. The
-- two remaining entries of an even row are given exactly: 3*T(n,2) = 3*T(n,n-1) = (-2)^n + 5 - 3n
-- (induction from the recurrence), which is 2^n + 5 - 3n >= 0 for even n.

open OMA.S_oeis_a392664 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392664.main := by
  have hb : ∀ n, 0 < n → T n 1 = 1 ∧ T n n = 1 := by
    rintro (_ | n) h <;> simp_all [T]
  have hrec : ∀ n k : ℕ, 1 < k → k < n + 1 →
      T (n + 1) k = (-3 * ((n : ℤ) + 1) + 3 * (k : ℤ) + 1) * T n (k - 1) +
        (-3 * (k : ℤ) + 3 + 1) * T n k := fun n k a b => by
    simp [T, a.ne', b.ne, a, b]
  have hp : ∀ m : ℕ, 3 * (m : ℤ) ≤ 2 ^ m + 5 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : (m : ℤ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      push_cast
      rw [pow_succ]
      omega
  have hu : ∀ n, 2 ≤ n → 3 * T n 2 = (-2 : ℤ) ^ n + 5 - 3 * n ∧
      3 * T n (n - 1) = (-2 : ℤ) ^ n + 5 - 3 * n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      have r := hb n (by omega)
      have r1 := hrec n 2 (by omega) (by omega)
      have r2 := hrec n n (by omega) (by omega)
      rw [show (2 : ℕ) - 1 = 1 from rfl, r.1] at r1
      rw [r.2] at r2
      rw [Nat.add_sub_cancel]
      push_cast at r1 ⊢
      exact ⟨by linear_combination 3 * r1 - 2 * ih.1, by linear_combination 3 * r2 - 2 * ih.2⟩
  have key : ∀ n : ℕ, (Even n → ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 ≤ T n k) ∧
      (¬ Even n → ∀ k : ℕ, 2 ≤ k → k + 1 ≤ n → T n k ≤ 0) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ k a b => by omega, fun h => (h ⟨0, rfl⟩).elim⟩
    | succ n ih =>
      obtain ⟨E, O⟩ := ih
      rw [Nat.even_add_one]
      refine ⟨fun h k a b => ?_, fun h k a b => ?_⟩
      · have he : Even (n + 1) := Nat.even_add_one.2 h
        rcases (by omega : k = 1 ∨ k = n + 1 ∨ k = 2 ∨ k = n ∨ (3 ≤ k ∧ k + 1 ≤ n)) with
          hk | hk | hk | hk | ⟨c, d⟩
        · simp [hk, hb (n + 1) n.succ_pos]
        · simp [hk, hb (n + 1) n.succ_pos]
        · have H := hu (n + 1) (by omega)
          rw [hk]
          linarith [H.1, Even.neg_pow he (2 : ℤ), hp (n + 1)]
        · have H := hu (n + 1) (by omega)
          rw [Nat.add_sub_cancel] at H
          rw [hk]
          linarith [H.2, Even.neg_pow he (2 : ℤ), hp (n + 1)]
        · rw [hrec n k (by omega) (by omega)]
          have a1 := O h (k - 1) (by omega) (by omega)
          have a2 := O h k (by omega) (by omega)
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 3 * n + 2 - 3 * k) (neg_nonneg.2 a1),
            mul_nonneg (by omega : (0 : ℤ) ≤ 3 * k - 4) (neg_nonneg.2 a2)]
      · rw [hrec n k (by omega) (by omega)]
        have a1 := E (not_not.1 h) (k - 1) (by omega) (by omega)
        have a2 := E (not_not.1 h) k (by omega) (by omega)
        nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 3 * n + 2 - 3 * k) a1,
          mul_nonneg (by omega : (0 : ℤ) ≤ 3 * k - 4) a2]
  exact fun n k he a b => (key n).1 he k a b
