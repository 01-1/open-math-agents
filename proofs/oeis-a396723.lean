import OMAStatements.S_oeis_a396723

-- Following the recurrence elimination in the earlier proofs (including
-- @caa1982), we obtain the recurrence directly from the first Lagrange basis polynomial.
open OMA.S_oeis_a396723 Polynomial Finset Lagrange

private noncomputable def firstBasis (n : ℕ) :=
  Lagrange.basis (Icc 1 (n + 1)) (fun k : ℕ => (k : ℚ)) 1

-- Every node has value one except the first.
private lemma interpolant_eq (n : ℕ) : p n = 1 - firstBasis n := by
  let s := Icc 1 (n + 1)
  have h : 1 ∈ s := by simp [s]
  have hs := sum_basis (v := fun k : ℕ => (k : ℚ)) Nat.cast_injective.injOn ⟨1, h⟩
  apply eq_sub_iff_add_eq.mpr
  rw [← hs, p, interpolate_apply]
  change (∑ i ∈ s, _) + firstBasis n = ∑ i ∈ s, _
  rw [← sum_erase_add _ _ h, ← sum_erase_add _ _ h]
  simp only [if_true, map_zero, zero_mul, add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1, s]

private noncomputable def scaled (n : ℕ) : ℚ := 4 ^ n * (firstBasis n).eval (-1 / 2)

private lemma scaled_succ (n : ℕ) :
    ((n : ℚ) + 1) * scaled (n + 1) = 4 * ((n : ℚ) + 2 - (-1 / 2)) * scaled n := by
  have h : firstBasis (n + 1) = basisDivisor (1 : ℚ) (n + 2) * firstBasis n := by
    unfold firstBasis Lagrange.basis
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1 + 1),
      erase_insert_of_ne (by omega : n + 1 + 1 ≠ 1), prod_insert]
    · simp [Nat.cast_add, Nat.cast_one, add_assoc]
    · simp
  rw [scaled, scaled, h, pow_succ, eval_mul, basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  rw [show (1 : ℚ) - (n + 2) = -(n + 1) by ring, inv_neg]
  field_simp
  ring

private lemma sequence_eq (n : ℕ) : a n = (scaled n - 4 ^ n) / 2 := by
  rw [a, interpolant_eq, eval_sub, eval_one, scaled]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a396723.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, sequence_eq, sequence_eq, sequence_eq]
  have h1 := scaled_succ (m + 1)
  have h0 := scaled_succ m
  push_cast at h1 h0 ⊢
  rw [pow_succ, pow_succ]
  linear_combination (1 / 2 : ℚ) * h1 - (2 : ℚ) * h0
