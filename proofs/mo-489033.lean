import OMAStatements.S_mo_489033

namespace OMA.X_mo_489033

open Polynomial OMA.S_mo_489033

noncomputable abbrev P : ℝ[X] := X - C 1
noncomputable abbrev Q : ℝ[X] := X - C (-1)

theorem leib (M N : ℕ) : derivative^[M] (seed N) =
    ∑ k ∈ Finset.range (M + 1),
      (M.choose k * N.descFactorial (M - k) * N.descFactorial k) •
        (P ^ (N - (M - k)) * Q ^ (N - k)) := by
  unfold seed
  rw [iterate_derivative_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_sub_pow, smul_mul_smul_comm, smul_smul,
    mul_assoc]

theorem coeff1 (n a k : ℕ) (hk : k ≤ n) :
    n.choose k * (n + a).descFactorial (n - k) * (n + a).descFactorial k =
      n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have := Nat.choose_mul_factorial_mul_factorial hk
  calc n.choose k * ((n - k).factorial * (n + a).choose (n - k)) *
        (k.factorial * (n + a).choose k)
      = (n.choose k * k.factorial * (n - k).factorial) *
          ((n + a).choose k * (n + a).choose (n - k)) := by ring
    _ = _ := by rw [this]

theorem coeff2 (n a i : ℕ) (hi : i ≤ n) :
    (n + 2 * a).choose (a + i) * (n + a).descFactorial (n + 2 * a - (a + i)) *
        (n + a).descFactorial (a + i) =
      (n + 2 * a).factorial * ((n + a).choose i * (n + a).choose (n - i)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a + i ≤ n + 2 * a by omega)
  have e1 : n + 2 * a - (a + i) = n + a - i := by omega
  rw [e1] at h1 ⊢
  have s1 : (n + a).choose (n + a - i) = (n + a).choose i := Nat.choose_symm (by omega)
  have s2 : (n + a).choose (a + i) = (n + a).choose (n - i) := by
    rw [← Nat.choose_symm (show a + i ≤ n + a by omega)]; congr 1; omega
  rw [s1, s2]
  calc (n + 2 * a).choose (a + i) * ((n + a - i).factorial * (n + a).choose i) *
        ((a + i).factorial * (n + a).choose (n - i))
      = ((n + 2 * a).choose (a + i) * (a + i).factorial * (n + a - i).factorial) *
          ((n + a).choose i * (n + a).choose (n - i)) := by ring
    _ = _ := by rw [h1]

end OMA.X_mo_489033

open OMA.X_mo_489033 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_489033.main := by
  have part1 : ∀ n a : ℕ, derivative^[n] (OMA.S_mo_489033.seed (n + a)) =
      n.factorial • (((X - C (1 : ℝ)) * (X - C (-1))) ^ a * OMA.S_mo_489033.jacobiScaled n a) := by
    intro n a
    rw [leib, OMA.S_mo_489033.jacobiScaled, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff1 n a k hk', mul_smul_comm, smul_smul, mul_comm (n.factorial) _]
    congr 1
    rw [show n + a - (n - k) = a + k by omega, show n + a - k = a + (n - k) by omega, mul_pow]
    ring
  have part2 : ∀ n a : ℕ, derivative^[n + 2 * a] (OMA.S_mo_489033.seed (n + a)) =
      (n + 2 * a).factorial • OMA.S_mo_489033.jacobiScaled n a := by
    intro n a
    rw [leib, OMA.S_mo_489033.jacobiScaled, Finset.smul_sum]
    rw [show n + 2 * a + 1 = a + (n + 1 + a) by ring, Finset.sum_range_add,
      Finset.sum_range_add]
    have z1 : ∑ k ∈ Finset.range a,
        ((n + 2 * a).choose k * (n + a).descFactorial (n + 2 * a - k) * (n + a).descFactorial k) •
          (P ^ (n + a - (n + 2 * a - k)) * Q ^ (n + a - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [(Nat.descFactorial_eq_zero_iff_lt).mpr (by omega)]
      simp
    have z2 : ∑ x ∈ Finset.range a,
        ((n + 2 * a).choose (a + (n + 1 + x)) *
            (n + a).descFactorial (n + 2 * a - (a + (n + 1 + x))) *
            (n + a).descFactorial (a + (n + 1 + x))) •
          (P ^ (n + a - (n + 2 * a - (a + (n + 1 + x)))) * Q ^ (n + a - (a + (n + 1 + x)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [(Nat.descFactorial_eq_zero_iff_lt (n := n + a) (k := a + (n + 1 + k))).mpr (by omega)]
      simp
    rw [z1, z2, zero_add, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff2 n a i hi', smul_smul]
    congr 1
    rw [show n + a - (n + 2 * a - (a + i)) = i by omega, show n + a - (a + i) = n - i by omega]
  refine ⟨part1, fun n a => ⟨part2 n a, fun x => ?_⟩⟩
  rw [part2]
  simp [Polynomial.IsRoot, Polynomial.eval_smul, nsmul_eq_mul, Nat.factorial_ne_zero]
