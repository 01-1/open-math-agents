import OMAStatements.S_oeis_a280430

open OMA.S_oeis_a280430

private lemma fib_shift_add (m : ℕ) : ∀ k : ℕ,
    (Nat.fib (m + k + 1) : ℤ) =
      (Nat.fib k : ℤ) * (Nat.fib m : ℤ) + (Nat.fib (k + 1) : ℤ) * (Nat.fib (m + 1) : ℤ)
  | 0 => by simp
  | 1 => by rw [Nat.fib_add_two]; push_cast; ring
  | k + 2 => by
    have h1 := fib_shift_add m k
    have h2 := fib_shift_add m (k + 1)
    have h4 : (Nat.fib (m + (k + 2) + 1) : ℤ) =
        (Nat.fib (m + k + 1) : ℤ) + (Nat.fib (m + (k + 1) + 1) : ℤ) := by
      have h3 : m + (k + 2) + 1 = (m + k + 1) + 2 := by omega
      have h3' : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
      rw [h3, Nat.fib_add_two, h3']; push_cast; rfl
    have h5 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      rw [Nat.fib_add_two]; push_cast; rfl
    have h6 : (Nat.fib (k + 2 + 1) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 1 + 1) : ℤ) := by
      have : k + 2 + 1 = (k + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]; push_cast; rfl
    rw [h4, h5, h6, h1, h2]
    ring

private lemma idx_add_three_mul (q c : ℕ) : idx (3 * q + c) = 2 * q + 2 * c / 3 := by
  unfold idx
  omega

private lemma a_shift (q c : ℕ) :
    a (3 * q + c) =
      ((3 * (q : ℤ) + (c : ℤ)) - 1) * (Nat.fib (2 * q + (2 * c / 3 + 2) + 1) : ℤ) -
      2 * (Nat.fib (2 * q + (2 * c / 3 + 1) + 1) : ℤ) +
      2 * (2 * (q : ℤ) + ((2 * c / 3 : ℕ) : ℤ)) + 6 := by
  unfold a fibAt
  rw [idx_add_three_mul]
  have h1 : 2 * q + 2 * c / 3 + 3 = 2 * q + (2 * c / 3 + 2) + 1 := by omega
  have h2 : 2 * q + 2 * c / 3 + 2 = 2 * q + (2 * c / 3 + 1) + 1 := by omega
  rw [h1, h2]
  push_cast
  ring

private lemma main_ge_16 (q r : ℕ) (hr : r < 3) :
    (∑ i ∈ Finset.range 17, denominator i * (if i ≤ 3 * q + (16 + r) then a (3 * q + (16 + r) - i) else 0)) =
      numerator (3 * q + (16 + r)) := by
  have hnum : numerator (3 * q + (16 + r)) = 0 := by
    unfold numerator
    have hlen : ([2, 2, 3, -7, -9, -6, 14, 12, 7, -7, -6, -3, 0, 1, 1] : List ℤ).length ≤
        3 * q + (16 + r) := by
      simp
      omega
    rw [List.getElem?_eq_none hlen]
    rfl
  rw [hnum]
  have hsub : ∀ i ∈ Finset.range 17,
      (if i ≤ 3 * q + (16 + r) then a (3 * q + (16 + r) - i) else 0) =
      a (3 * q + (16 + r - i)) := by
    intro i hi
    have hi16 : i ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [if_pos (by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl fun i hi => by rw [hsub i hi]]
  interval_cases r <;> (
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [denominator, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      zero_mul, add_zero, one_mul, neg_mul]
    norm_num only
    simp only [a_shift, fib_shift_add]
    norm_num [Nat.fib]
    ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  by_cases h : j < 16
  · interval_cases j <;> decide
  · have hge : 16 ≤ j := by omega
    set k := j - 16
    have hj : j = 3 * (k / 3) + (16 + k % 3) := by omega
    rw [hj]
    exact main_ge_16 (k / 3) (k % 3) (Nat.mod_lt k (by decide))
