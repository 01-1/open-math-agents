import OMAStatements.S_mo_422539

namespace OMA.X_mo_422539

open MvPolynomial OMA.S_mo_422539

theorem inv1 (a : ℕ → ℂ) (n : ℕ) : bind₁ (triangular a) (triangular a n) = X n := by
  cases n with
  | zero => simp [triangular]
  | succ m => simp [triangular]

theorem deg (a : ℕ → ℂ) (n : ℕ) : (triangular a n).totalDegree ≤ n + 1 ∧
    (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
    IsWeightedHomogeneous (fun j => j + 1) (triangular a n) (n + 1) := by
  cases n with
  | zero =>
    refine ⟨by simp [triangular], ?_, ?_⟩
    · intro j hj; simp [triangular, vars_X] at hj; omega
    · simpa [triangular] using isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0
  | succ m =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [triangular]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        simp [totalDegree_X_pow]
      · simp
    · intro j hj
      simp only [triangular] at hj
      have h1 := vars_sub_subset _ hj
      rw [Finset.mem_union] at h1
      rcases h1 with h | h
      · have h2 := vars_mul _ _ h
        rw [Finset.mem_union, vars_C] at h2
        rcases h2 with h3 | h3
        · simp at h3
        · have := vars_pow _ _ h3
          rw [vars_X] at this
          simp at this; omega
      · rw [vars_X] at h; simp at h; omega
    · simp only [triangular]
      apply IsWeightedHomogeneous.sub
      · have h1 := (isWeightedHomogeneous_C (fun j : ℕ => j + 1) (a m)).mul
          ((isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0).pow (m + 2))
        simpa using h1
      · simpa using isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) (m + 1)

theorem ne_X (a : ℕ → ℂ) (n : ℕ) : triangular a (n + 1) ≠ X (n + 1) := by
  intro h
  have := congrArg (coeff (Finsupp.single (n + 1) 1)) h
  simp only [triangular, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at this
  rw [if_neg] at this
  · norm_num at this
  · intro h'
    have := congrArg (fun f => f 0) h'
    simp at this

end OMA.X_mo_422539

open OMA.X_mo_422539 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  refine ⟨inv1 a, deg a, ne_X a, fun p => ?_⟩
  rw [bind₁_bind₁]
  have : (fun i => bind₁ (OMA.S_mo_422539.triangular a) (OMA.S_mo_422539.triangular a i)) = X :=
    funext (inv1 a)
  rw [this, bind₁_X_left]
  rfl
