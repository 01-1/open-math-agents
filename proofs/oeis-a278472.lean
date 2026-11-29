import OMAStatements.S_oeis_a278472

-- Problem: A278472: a(n) = Sum_{i=0..n} Fibonacci(i+1)*binomial(2*n-i+2, n+2).
-- Upstream: formal-conjectures statements/oeis-a278472.lean (declaration OMA.S_oeis_a278472.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Status: proved here (the conjectured recurrence holds for the series as defined).
-- Proof idea: S = sqrt(R) satisfies S^2 = R, so 2 R S' = R' S (rel2). The series F = (A + B S) / C
-- satisfies C F = A + B S (rel1). Writing M(n) for the left side of the conjectured recurrence, an
-- explicit operator Q gives sum_i q_i(n) M(n + i) as a polynomial combination of shifted instances
-- of rel1 and rel2 (certQ, found by exact linear algebra), so M(n) = 0 follows by induction from the
-- first values, which are computed exactly from rel1 and rel2 (the leading q is nonzero there).

namespace OMA.P_oeis_a278472

open OMA.S_oeis_a278472 PowerSeries

theorem hR1 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

theorem ode : 2 * R * d⁄dX ℚ S = d⁄dX ℚ R * S := by
  have h := congrArg (d⁄dX ℚ) S_sq
  rw [pow_two, Derivation.leibniz, smul_eq_mul] at h
  rw [← h, ← S_sq]
  ring

theorem hRC : R = C (1 : ℚ) + C (-4 : ℚ) * X ^ 1 := by grind [R, map_one, map_neg, map_ofNat]

theorem hDR : d⁄dX ℚ R = C (-4 : ℚ) := by simp [hRC, smul_eq_mul, mul_zero]

theorem E2 : C (2 : ℚ) * d⁄dX ℚ S + C (-8 : ℚ) * X ^ 1 * d⁄dX ℚ S - (C (-4 : ℚ) * S) = 0 := by
  have h := ode
  rw [hDR, hRC] at h
  simp only [map_one, map_neg, map_ofNat] at h ⊢
  grind

theorem cx (c : ℚ) (j n : ℕ) (f : ℚ⟦X⟧) (h : j ≤ n) :
    coeff n (C c * X ^ j * f) = c * coeff (n - j) f := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos h]

theorem cx0 (c : ℚ) (n : ℕ) (f : ℚ⟦X⟧) : coeff n (C c * f) = c * coeff n f := coeff_C_mul _ _ _

theorem cc (c : ℚ) (j n : ℕ) (h : n ≠ j) : coeff n (C c * X ^ j) = 0 := by aesop

theorem cc0 (c : ℚ) (n : ℕ) (h : n ≠ 0) : coeff n (C c : ℚ⟦X⟧) = 0 := by grind [coeff_C]

theorem rel2 (m : ℕ) : (2 : ℚ) * (coeff (m + 2) S * ((m : ℚ) + 2)) + (-8 : ℚ) * (coeff (m + 1) S * ((m : ℚ) + 1)) - ((-4 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 1)) E2
  simp (disch := omega) only [map_add, map_sub, map_zero, cx, cx0, coeff_derivative] at h
  grind

noncomputable def F : ℚ⟦X⟧ := ((1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹)

theorem a_eq (n : ℕ) : a n = coeff (n + 2) F := rfl

theorem hF : F * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) = 1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S := by
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [show (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) = C (2 : ℚ) + C (-16 : ℚ) * X ^ 1 + C (30 : ℚ) * X ^ 2 + C (8 : ℚ) * X ^ 3 from by simp only [map_neg, map_ofNat] <;> ring]
    simp), mul_one]

theorem E1 : C (2 : ℚ) * F + C (-16 : ℚ) * X ^ 1 * F + C (30 : ℚ) * X ^ 2 * F + C (8 : ℚ) * X ^ 3 * F - (C (-1 : ℚ) * S + C (3 : ℚ) * X ^ 1 * S + C (2 : ℚ) * X ^ 2 * S) - (C (1 : ℚ) + C (-5 : ℚ) * X ^ 1 + C (4 : ℚ) * X ^ 2) = 0 := by
  have h := hF
  simp only [map_one, map_neg, map_ofNat]
  grind

theorem rel1 (m : ℕ) : (2 : ℚ) * coeff (m + 3) F + (-16 : ℚ) * coeff (m + 2) F + (30 : ℚ) * coeff (m + 1) F + (8 : ℚ) * coeff (m) F - ((-1 : ℚ) * coeff (m + 3) S + (3 : ℚ) * coeff (m + 2) S + (2 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 3)) E1
  simp only [map_add, map_sub, map_zero] at h
  simp (disch := omega) only [cx, cc, cc0] at h
  simp only [cx0, sub_zero, add_zero] at h
  grind

theorem cz (c : ℚ) (j n : ℕ) (f : ℚ⟦X⟧) (h : n < j) : coeff n (C c * X ^ j * f) = 0 := by grind [mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_zero]

theorem ccj (c : ℚ) (j n : ℕ) (h : n = j) : coeff n (C c * X ^ j) = c := by aesop

theorem cc0' (c : ℚ) : coeff 0 (C c : ℚ⟦X⟧) = c := by simp

theorem S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero (a := (R - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    unfold S
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff (S - 1) = 0 := h1
  grind

theorem hs0 : coeff 0 S = 1 := by rw [coeff_zero_eq_constantCoeff_apply, S_const]

theorem hs1 : coeff 1 S = (-2 : ℚ) := by
  have h := congrArg (coeff 0) E2
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz] at h
  try simp only [cx0, coeff_derivative] at h
  norm_num [hs0] at h ⊢ <;> linarith

theorem hs2 : coeff 2 S = (-2 : ℚ) := by
  have h := congrArg (coeff 1) E2
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz] at h
  try simp only [cx0, coeff_derivative] at h
  norm_num [hs1] at h ⊢ <;> linarith

theorem hs3 : coeff 3 S = (-4 : ℚ) := by
  have h := congrArg (coeff 2) E2
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz] at h
  try simp only [cx0, coeff_derivative] at h
  norm_num [hs2] at h ⊢ <;> linarith

theorem hs4 : coeff 4 S = (-10 : ℚ) := by
  have h := congrArg (coeff 3) E2
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz] at h
  try simp only [cx0, coeff_derivative] at h
  norm_num [hs3] at h ⊢ <;> linarith

theorem hs5 : coeff 5 S = (-28 : ℚ) := by grind only [hs4, rel2]

theorem hs6 : coeff 6 S = (-84 : ℚ) := by grind only [hs5, rel2]

theorem hf0 : coeff 0 F = (0 : ℚ) := by
  have h := congrArg (coeff 0) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs0, hs4, hs5, hs6] at h ⊢ <;> linarith

theorem hf0c : constantCoeff F = (0 : ℚ) := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf0

theorem hf1 : coeff 1 F = (0 : ℚ) := by
  have h := congrArg (coeff 1) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs0, hs1, hs4, hs5, hs6, hf0] at h ⊢ <;> linarith

theorem hf2 : coeff 2 F = (1 : ℚ) := by
  have h := congrArg (coeff 2) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs0, hs1, hs2, hs5, hs6, hf0, hf1] at h ⊢ <;> linarith

theorem hf3 : coeff 3 F = (5 : ℚ) := by
  have h := congrArg (coeff 3) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs1, hs2, hs3, hs5, hs6, hf0, hf1, hf2] at h ⊢ <;> linarith

theorem hf4 : coeff 4 F = (22 : ℚ) := by
  have h := congrArg (coeff 4) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs2, hs3, hs4, hs5, hs6, hf0, hf1, hf2, hf3] at h ⊢ <;> linarith

theorem hf5 : coeff 5 F = (92 : ℚ) := by
  have h := congrArg (coeff 5) E1
  simp only [map_add, map_sub, map_zero] at h
  try simp (disch := omega) only [cx, cz, cc, ccj, cc0, cc0'] at h
  try simp only [cx0] at h
  norm_num [hs2, hs3, hs4, hs5, hs6, hf0, hf1, hf2, hf3, hf4] at h ⊢ <;> linarith

theorem hf6 : coeff 6 F = (376 : ℚ) := by grind only [hf4, hs6, hf3, hs5, hf5, hs4, rel1]

theorem ha0 : a 0 = (1 : ℚ) := by rw [a_eq]; exact hf2

theorem ha1 : a 1 = (5 : ℚ) := by rw [a_eq]; exact hf3

theorem ha2 : a 2 = (22 : ℚ) := by rw [a_eq]; exact hf4

theorem ha3 : a 3 = (92 : ℚ) := by rw [a_eq]; exact hf5

theorem ha4 : a 4 = (376 : ℚ) := by rw [a_eq]; exact hf6

noncomputable def Mv (n : ℕ) : ℚ := ((n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 7 * (n : ℚ) + 2) * a n
      + (-8 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 32 * (n : ℚ) - 12) * a (n - 1)
      + (15 * (n : ℚ) ^ 3 - 38 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 14) * a (n - 2)
      + (4 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 4) * a (n - 3)

theorem base3 : Mv 3 = 0 := by grind [Mv, ha0, ha1, ha2, ha3, ha4]

theorem base4 : Mv 4 = 0 := by grind [Mv, ha0, ha1, ha2, ha3, ha4]

theorem certQ (k : ℕ) : ((-832 / 15 : ℚ) + (-256 / 135 : ℚ) * ((k : ℚ) + 3) ^ 1) * Mv (k + 3) + ((3904 / 135 : ℚ) + (64 / 135 : ℚ) * ((k : ℚ) + 3) ^ 1) * Mv (k + 4) + ((-4 : ℚ)) * Mv (k + 5) = 0 := by
  unfold Mv
  rw [show k + 3 - 1 = k + 2 from by omega, show k + 3 - 2 = k + 1 from by omega, show k + 3 - 3 = k from by omega, show k + 4 - 1 = k + 3 from by omega, show k + 4 - 2 = k + 2 from by omega, show k + 4 - 3 = k + 1 from by omega, show k + 5 - 1 = k + 4 from by omega, show k + 5 - 2 = k + 3 from by omega, show k + 5 - 3 = k + 2 from by omega]
  simp only [a_eq]
  have r1_50 := rel1 (k + 2)
  have r1_51 := rel1 (k + 3)
  have r1_52 := rel1 (k + 4)
  have r2_48 := rel2 (k + 2)
  have r2_49 := rel2 (k + 3)
  have r2_50 := rel2 (k + 4)
  have r2_51 := rel2 (k + 5)
  grind

theorem Mv_zero : ∀ n : ℕ, 3 ≤ n → Mv n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 5
    · interval_cases n
      · exact base3
      · exact base4
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have hc := certQ k
      have hq : ((-4 : ℚ)) ≠ 0 := by simp
      have hm : ((-4 : ℚ)) * Mv (k + 5) = 0 := by grind
      exact (mul_eq_zero.mp hm).resolve_left hq

theorem main' : ∀ n : ℕ, 3 ≤ n → ((n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 7 * (n : ℚ) + 2) * a n
      + (-8 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 32 * (n : ℚ) - 12) * a (n - 1)
      + (15 * (n : ℚ) ^ 3 - 38 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 14) * a (n - 2)
      + (4 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 4) * a (n - 3) = 0 := fun n hn => Mv_zero n hn

end OMA.P_oeis_a278472

theorem OMA.solution : type_of% @OMA.S_oeis_a278472.main := OMA.P_oeis_a278472.main'
