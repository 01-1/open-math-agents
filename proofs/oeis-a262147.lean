import OMAStatements.S_oeis_a262147

open OMA.S_oeis_a262147 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262147.main := by
  intro n
  have hb (k : ℕ) : base (2 * (k + 1)) = 49 * base (2 * k) + 864 := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, base, base]
    have h₀ : (2 * k) % 2 = 0 := by omega
    have h₁ : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [h₀, h₁]
    ring
  have ho (k : ℕ) : base (2 * (k + 1) + 1) = 49 * base (2 * k + 1) + 1536 := by
    simp only [base, hb]
    have h₀ : (2 * k) % 2 = 0 := by omega
    have h₁ : (2 * (k + 1)) % 2 = 0 := by omega
    simp [h₀, h₁]
    ring
  have hp (d : ℕ) : phase (n + 6 * d) = phase n :=
    Fin.ext (by change (n + 6 * d) % 6 = n % 6; omega)
  have hd (d : ℕ) : (n + 6 * d) / 6 = n / 6 + d := by omega
  change terms (n + 6 * 2) = 50 * terms (n + 6 * 1) - 49 * terms n
  simp only [terms, hp, hd]
  generalize n / 6 = k
  generalize phase n = p
  have hb₁ := hb k
  have ho₁ := ho k
  have hb₂ := hb (k + 1)
  have ho₂ := ho (k + 1)
  change base (2 * (k + 2)) = _ at hb₂
  change base (2 * (k + 2) + 1) = _ at ho₂
  have hdiv (j : ℕ) : (base (2 * j + 1) + 18) % 7 = 0 := by
    rw [base]
    omega
  have hdiv₀ := hdiv k
  have hdiv₁ := hdiv (k + 1)
  have hdiv₂ := hdiv (k + 2)
  fin_cases p <;> simp [block] at * <;> omega