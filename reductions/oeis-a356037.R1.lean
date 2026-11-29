import OMAStatements.S_oeis_a356037

-- Reduction oeis-a356037.R1 of A356037 at n = 3 (Pollock's tetrahedral numbers conjecture).
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the lower bound. 17 is not a sum of four numbers binomial(k,3) (the only such values
-- up to 17 are 0, 1, 4, 10), so no m ≤ 4 works. What remains: every N is a sum of five numbers
-- binomial(k,3), split into a finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a356037_R1

/-- Finite range: every `N < 10^6` is a sum of five numbers `binomial(k,3)`. -/
def H1 : Prop :=
  ∀ N : ℕ, N < 10 ^ 6 → ∃ x : Fin 5 → ℕ, ∑ i, (x i).choose 3 = N

/-- Tail: every `N ≥ 10^6` is a sum of five numbers `binomial(k,3)`. -/
def H2 : Prop :=
  ∀ N : ℕ, 10 ^ 6 ≤ N → ∃ x : Fin 5 → ℕ, ∑ i, (x i).choose 3 = N

theorem lt_seven {x : ℕ} (h : x.choose 3 ≤ 17) : x < 7 := by
  by_contra hx
  have : Nat.choose 7 3 ≤ x.choose 3 := Nat.choose_le_choose 3 (not_lt.mp hx)
  have h35 : Nat.choose 7 3 = 35 := by decide
  omega

/-- The finite check: four values `binomial(a,3)` with `a < 7` never sum to 17. -/
theorem fin_check : ∀ a < 7, ∀ b < 7, ∀ c < 7, ∀ d < 7,
    a.choose 3 + b.choose 3 + c.choose 3 + d.choose 3 ≠ 17 := by
  decide

/-- If every natural number is a sum of `m` values `binomial(k,3)` with `m ≤ 4`, then so is 17
with exactly four of them (pad with zeros), which is impossible. -/
theorem not_enough {m : ℕ} (hm : m < 5) : ¬ OMA.S_oeis_a356037.Enough m := by
  intro h
  obtain ⟨x, hx⟩ := h 17
  have z : (0 : ℕ) < 7 := by norm_num
  have c0 : Nat.choose 0 3 = 0 := rfl
  interval_cases m
  · simp at hx
  · rw [Fin.sum_univ_one] at hx
    exact fin_check (x 0) (lt_seven (by omega)) 0 z 0 z 0 z (by rw [c0]; omega)
  · rw [Fin.sum_univ_two] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega)) 0 z 0 z
      (by rw [c0]; omega)
  · rw [Fin.sum_univ_three] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega))
      (x 2) (lt_seven (by omega)) 0 z (by rw [c0]; omega)
  · rw [Fin.sum_univ_four] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega))
      (x 2) (lt_seven (by omega)) (x 3) (lt_seven (by omega)) hx

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356037.main := by
  intro h1 h2
  refine ⟨fun N => if hs : N < 10 ^ 6 then h1 N hs else h2 N (not_lt.mp hs), ?_⟩
  intro m hm
  by_contra hlt
  exact not_enough (not_le.mp hlt) hm

end OMA.R_oeis_a356037_R1
