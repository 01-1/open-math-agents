import OMAReductions.R_Erdos396_erdos_396_R1

-- Original finite-case certificate: @marcusbuffett (#13123).
-- Retains @CataP97's single-witness binary-splitting argument (#39261).
-- Replaces its induction with Mathlib's descending-factorial product identity.

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1.H1 := by
  intro k hk
  have h : Nat.descFactorial 45153 5 ∣ Nat.centralBinom 45153 := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide),
      Nat.factorial_eq_factorialBinarySplitting]
    decide +kernel
  exact ⟨45153, (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (by omega))).trans h⟩

