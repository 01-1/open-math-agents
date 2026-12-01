import OMAStatements.S_oeis_a366032

open OMA.S_oeis_a366032

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main := by
  have h5 : primeAt 3 = 5 := Nat.nth_prime_two_eq_five
  have h3 : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
  have hb (k : ℕ) : replacementBottom 3 k = Nat.dist 1 (Nat.dist 3 k) := by
    simp [replacementBottom, primePrefix, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, bottom, Nat.dist]
  have h7 : IsLeast (replacements 3) 7 := by
    constructor
    · change primeAt 2 < 7 ∧ Odd (7 : ℕ) ∧ replacementBottom 3 7 ≠ 1
      norm_num [h3, hb, Nat.dist]
    · intro k hk
      change primeAt 2 < k ∧ Odd k ∧ replacementBottom 3 k ≠ 1 at hk
      rw [h3] at hk
      have hk5 : k ≠ 5 := by
        rintro rfl
        exact hk.2.2 (by norm_num [hb, Nat.dist])
      obtain ⟨a, ha⟩ := hk.2.1
      omega
  refine ⟨?_, h7, ⟨7, h7, by norm_num [h5]⟩⟩
  intro n hn hterm hg
  obtain ⟨k, hk, he⟩ := hterm
  have heq : k = primeAt n := by omega
  have hbad := hk.1
  change primeAt (n - 1) < k ∧ Odd k ∧ replacementBottom n k ≠ 1 at hbad
  exact hbad.2.2 (heq ▸ hg n (by omega))
