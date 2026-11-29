import OMAStatements.S_oeis_a347285
import Mathlib

def OMA.a347285_D (l : List ℕ) : ℤ :=
  ((l.zip l.tail).map (fun q => |(q.1 : ℤ) - q.2|)).sum

open OMA.S_oeis_a347285 OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a347285.main := by
  intro n hn
  have M : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have P := Nat.prime_nth_prime
  have lt : ∀ i, 0 < e n i → e n (i + 1) < e n i := fun i h =>
    Nat.log_lt_of_lt_pow (pow_ne_zero _ (P i).ne_zero) (Nat.pow_lt_pow_left (M i.lt_succ_self) h.ne')
  have pos : ∀ i, 2 ≤ e n i → 0 < e n (i + 1) := fun i h => by
    obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (p i) (P i).ne_zero
    apply Nat.log_pos (P (i + 1)).one_lt
    calc p (i + 1) ≤ p (Nat.count Nat.Prime r) := M.monotone (M.lt_iff_lt.1 (by unfold p; rwa [Nat.nth_count hr]))
      _ = r := Nat.nth_count hr
      _ ≤ p i * p i := h2.trans (Nat.mul_le_mul_right _ (P i).two_le)
      _ ≤ p i ^ e n i := by rw [← sq]; exact Nat.pow_le_pow_right (P i).pos h
  have key : ∀ m i, 0 < e n i → e n i ≤ m → ∃ rest,
      ((List.range' i m).map (e n)).takeWhile (fun x => 0 < x) = e n i :: rest ∧
      a347285_D (e n i :: rest) = (e n i : ℤ) - 1 := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro i h1 h2
      rw [List.range'_succ, List.map_cons, List.takeWhile_cons_of_pos (by simpa using h1)]
      by_cases h : 0 < e n (i + 1)
      · obtain ⟨rest, hr, hD⟩ := ih (i + 1) h (by have := lt i h1; omega)
        refine ⟨_, by rw [hr], ?_⟩
        simp only [a347285_D, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at hD ⊢
        rw [hD, abs_of_nonneg (by have := lt i h1; omega)]
        ring
      · refine ⟨[], ?_, by simp [a347285_D]; by_contra; exact h (pos i (by omega))⟩
        cases m <;> simp [List.range'_succ, show e n (i + 1) = 0 by omega]
  obtain ⟨rest, hr, hD⟩ := key (n + 1) 0 (by simp [e]; omega) (by simp [e])
  rw [S, row, if_neg (by omega), List.range_eq_range', hr, ← a347285_D, hD]
  simp [e]
