import OMAStatements.S_oeis_a112701

/-!
Proof. With n = k + 2 the partial sums up to k cancel (the three coefficients add up to 0), and
what is left is 7^(k+2) times the Catalan ratio (k+3) C(k+2) = 2 (2k+3) C(k+1), which comes from
`Nat.succ_mul_centralBinom_succ`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a112701.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (k + 1).succ_mul_centralBinom_succ
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  zify at h
  simp [OMA.S_oeis_a112701.a, Finset.sum_range_succ, add_assoc] at h ⊢
  exact mul_left_cancel₀ (by positivity : (k : ℤ) + 2 ≠ 0) (by linear_combination 7 ^ (k + 2) * h)
