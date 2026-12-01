import OMAStatements.S_oeis_a081278

namespace OMA.X_oeis_a081278

def S (m n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (2 ^ i * (i : ℚ) ^ m)

theorem step (m n : ℕ) : S m (n + 1) = S m n +
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (2 ^ (i + 1) * ((i : ℚ) + 1) ^ m) := by
  have h := Finset.sum_choose_succ_mul (R := ℚ) (fun i _ => (2 : ℚ) ^ i * (i : ℚ) ^ m) n
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h

theorem closed (n : ℕ) : S 0 n = 3 ^ n ∧ 3 * S 1 n = 2 * n * 3 ^ n ∧
    9 * S 2 n = 3 ^ n * (4 * n ^ 2 + 2 * n) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e0 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (2 ^ (i + 1) * ((i : ℚ) + 1) ^ 0) =
        2 * S 0 n := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (2 ^ (i + 1) * ((i : ℚ) + 1) ^ 1) =
        2 * S 1 n + 2 * S 0 n := by
      unfold S
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (2 ^ (i + 1) * ((i : ℚ) + 1) ^ 2) =
        2 * S 2 n + 4 * S 1 n + 2 * S 0 n := by
      unfold S
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [step 0, step 1, step 2, e0, e1, e2]
    push_cast
    refine ⟨by rw [h0]; ring, by linear_combination 3 * h1 + 6 * h0, ?_⟩
    linear_combination 3 * h2 + 12 * h1 + 18 * h0

theorem dvd4 (k : ℕ) : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
  rcases k with _ | j
  · norm_num
  · rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      exact ⟨2 ^ (t + t) * (t + 1) * (t + t + 1 + 4), by ring⟩
    · subst ht
      exact ⟨2 ^ (2 * t + 1) * (2 * t + 1 + 1 + 1) * (t + 3), by ring⟩

end OMA.X_oeis_a081278

open OMA.X_oeis_a081278 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  apply Nat.cast_injective (R := ℚ)
  have ha : ((OMA.S_oeis_a081278.a n : ℕ) : ℚ) = (S 2 n + 5 * S 1 n + 4 * S 0 n) / 4 := by
    unfold OMA.S_oeis_a081278.a S
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_div (dvd4 k) (by norm_num)]
    push_cast
    ring
  obtain ⟨h0, h1, h2⟩ := closed n
  push_cast
  rw [ha]
  linear_combination (1 / 4 : ℚ) * h2 + (15 / 4 : ℚ) * h1 + 9 * h0
