import OMAStatements.S_oeis_a352654

namespace A352654Proof
open PowerSeries Finset OMA.S_oeis_a352654
noncomputable section

def targetSum (m : ℕ) : ℚ :=
  ∑ j ∈ range m, (m.choose (j + 1) : ℚ) * ((m + j + 1).choose (j + 1) : ℚ) * (m.choose j : ℚ)

lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (m n : ℕ) :
    coeff n ((1 + X : R⟦X⟧) ^ m) = (m.choose n : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have h : ∀ i ∈ range (m + 1),
      coeff n ((X : R⟦X⟧) ^ i * (m.choose i : R⟦X⟧)) = if i = n then (m.choose n : R) else 0 := by
    intro i _
    rw [mul_comm, ← map_natCast C, coeff_C_mul, coeff_X_pow]
    by_cases hin : i = n
    · subst hin; simp
    · simp [hin, Ne.symm hin]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range, not_lt] at hn
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

def invPowYZ (m : ℕ) : B :=
  mk fun k => ((m + k).choose k : U) * (X : U) ^ k

def P0 : B := 1 - C (X : U) * (X : B)
def P1 : B := C (1 + (X : U)) * (1 + (X : B))

lemma P0_mul_invPowYZ_zero : P0 * invPowYZ 0 = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [P0, invPowYZ]
  | succ k =>
    have hmul : C (X : U) * (X : B) * invPowYZ 0 = (X : B) * (C (X : U) * invPowYZ 0) := by ring
    calc coeff (k + 1) (P0 * invPowYZ 0)
        = coeff (k + 1) (invPowYZ 0) - coeff (k + 1) ((X : B) * (C (X : U) * invPowYZ 0)) := by
            simp only [P0, sub_mul, one_mul, hmul, map_sub]
      _ = coeff (k + 1) (invPowYZ 0) - (X : U) * coeff k (invPowYZ 0) := by
            rw [coeff_succ_X_mul, coeff_C_mul]
      _ = 0 := by
            simp only [invPowYZ, coeff_mk, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
            ring
      _ = coeff (k + 1) (1 : B) := by simp

lemma P0_mul_invPowYZ_succ (m : ℕ) : P0 * invPowYZ (m + 1) = invPowYZ m := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [P0, invPowYZ]
  | succ k =>
    have hmul : C (X : U) * (X : B) * invPowYZ (m + 1) =
        (X : B) * (C (X : U) * invPowYZ (m + 1)) := by ring
    calc coeff (k + 1) (P0 * invPowYZ (m + 1))
        = coeff (k + 1) (invPowYZ (m + 1)) -
            coeff (k + 1) ((X : B) * (C (X : U) * invPowYZ (m + 1))) := by
            simp only [P0, sub_mul, one_mul, hmul, map_sub]
      _ = coeff (k + 1) (invPowYZ (m + 1)) - (X : U) * coeff k (invPowYZ (m + 1)) := by
            rw [coeff_succ_X_mul, coeff_C_mul]
      _ = coeff (k + 1) (invPowYZ m) := by
            simp only [invPowYZ, coeff_mk]
            have hchoose : (m + 1 + (k + 1)).choose (k + 1) =
                (m + 1 + k).choose k + (m + (k + 1)).choose (k + 1) := by
              have := Nat.choose_succ_succ (m + k + 1) k
              have e1 : m + 1 + (k + 1) = m + k + 1 + 1 := by omega
              have e2 : m + 1 + k = m + k + 1 := by omega
              have e3 : m + (k + 1) = m + k + 1 := by omega
              rw [e1, e2, e3, this, Nat.add_comm]
            rw [hchoose, Nat.cast_add]
            ring

def Gx (m : ℕ) : B := P1 ^ m * invPowYZ m
def G : T := mk Gx

lemma denom_eq : (1 - x - x * y - y * z - x * z - x * y * z : T) = C P0 - X * C P1 := by
  dsimp [x, y, z, P0, P1]
  simp only [map_sub, map_add, map_mul, map_one]
  ring

lemma denom_mul_G : (1 - x - x * y - y * z - x * z - x * y * z) * G = 1 := by
  rw [denom_eq]
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    have hmul : X * C P1 * G = X * (C P1 * G) := by ring
    rw [sub_mul, hmul, map_sub, coeff_C_mul, coeff_zero_X_mul, sub_zero]
    simp [G, Gx, P0_mul_invPowYZ_zero]
  | succ m =>
    have hmul : X * C P1 * G = X * (C P1 * G) := by ring
    rw [sub_mul, hmul, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul]
    simp only [G, coeff_mk, Gx]
    calc P0 * (P1 ^ (m + 1) * invPowYZ (m + 1)) - P1 * (P1 ^ m * invPowYZ m)
        = P1 ^ (m + 1) * (P0 * invPowYZ (m + 1)) - P1 ^ (m + 1) * invPowYZ m := by ring
      _ = 0 := by rw [P0_mul_invPowYZ_succ, sub_self]
      _ = coeff (m + 1) (1 : T) := by simp

lemma coeff_r_Gx (m r : ℕ) :
    coeff r (Gx m) =
      ∑ k ∈ range (r + 1),
        C ((m.choose (r - k) : ℚ) * ((m + k).choose k : ℚ)) *
          ((X : U) ^ k * (1 + (X : U)) ^ m) := by
  have hP1 : P1 ^ m = C ((1 + (X : U)) ^ m) * (1 + (X : B)) ^ m := by
    simp only [P1, mul_pow, map_pow]
  have hGx : Gx m = C ((1 + (X : U)) ^ m) * (invPowYZ m * (1 + (X : B)) ^ m) := by
    rw [Gx, hP1]; ring
  rw [hGx, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [coeff_one_add_X_pow]
  simp only [invPowYZ, coeff_mk, map_mul, map_natCast]
  ring

lemma coeff_Gx (m r s : ℕ) :
    coeff s (coeff r (Gx m)) =
      ∑ k ∈ range (r + 1),
        (m.choose (r - k) : ℚ) * ((m + k).choose k : ℚ) *
          (if k ≤ s then (m.choose (s - k) : ℚ) else 0) := by
  rw [coeff_r_Gx, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hks
  · rw [coeff_one_add_X_pow]
  · ring

lemma coeff_G_first (m : ℕ) : coeff (m + 1) (coeff m (coeff m G)) = targetSum m := by
  simp only [G, coeff_mk, coeff_Gx, Finset.sum_range_succ']
  have h0 : (m.choose (m - 0) : ℚ) * ((m + 0).choose 0 : ℚ) *
      (if 0 ≤ m + 1 then (m.choose (m + 1 - 0) : ℚ) else 0) = 0 := by
    simp
  rw [h0, add_zero]
  unfold targetSum
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  rw [if_pos (by omega)]
  have c1 : m.choose (m - (j + 1)) = m.choose (j + 1) := Nat.choose_symm (by omega)
  have c2 : m + (j + 1) = m + j + 1 := by omega
  have c3 : m.choose (m + 1 - (j + 1)) = m.choose j := by
    have : m + 1 - (j + 1) = m - j := by omega
    rw [this, Nat.choose_symm (by omega)]
  rw [c1, c2, c3]

lemma coeff_G_second (m : ℕ) : coeff m (coeff (m + 1) (coeff m G)) = targetSum m := by
  simp only [G, coeff_mk, coeff_Gx]
  rw [Finset.sum_range_succ]
  have htop : ¬ (m + 1 ≤ m) := by omega
  rw [if_neg htop, mul_zero, add_zero, Finset.sum_range_succ']
  have h0 : (m.choose (m + 1 - 0) : ℚ) * ((m + 0).choose 0 : ℚ) *
      (if 0 ≤ m then (m.choose (m - 0) : ℚ) else 0) = 0 := by
    simp
  rw [h0, add_zero]
  unfold targetSum
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  rw [if_pos (by omega)]
  have c1 : m.choose (m + 1 - (j + 1)) = m.choose j := by
    have : m + 1 - (j + 1) = m - j := by omega
    rw [this, Nat.choose_symm (by omega)]
  have c2 : m + (j + 1) = m + j + 1 := by omega
  have c3 : m.choose (m - (j + 1)) = m.choose (j + 1) := Nat.choose_symm (by omega)
  rw [c1, c2, c3]
  ring

lemma iter_deriv_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    Polynomial.derivative^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[n] (f i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, map_sum]

lemma iter_deriv_C_mul (n : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    Polynomial.derivative^[n] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[n] p := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih]

lemma P_expansion (m : ℕ) :
    P m = ∑ k ∈ range (m + 1),
      Polynomial.C ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 : ℚ) ^ k)⁻¹) *
        (Polynomial.X - Polynomial.C 1) ^ k := by
  let u : Polynomial ℚ := Polynomial.X - Polynomial.C 1
  have hsq : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) = u * (u + Polynomial.C 2) := by
    dsimp [u]; simp only [map_one, map_ofNat]; ring
  have hpow : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ^ m =
      ∑ k ∈ range (m + 1),
        Polynomial.C ((m.choose k : ℚ) * (2 : ℚ) ^ (m - k)) * u ^ (m + k) := by
    rw [hsq, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    simp only [map_mul, map_natCast, map_pow, pow_add]
    ring
  unfold P
  rw [hpow, iter_deriv_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iter_deriv_C_mul]
  have hd := Polynomial.iterate_derivative_X_sub_pow (m + k) m (1 : ℚ)
  change Polynomial.derivative^[m] (u ^ (m + k)) = _ at hd
  rw [hd, Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm_add]
  rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc, ← mul_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_mul]
  congr 1; congr 1
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m : (2 : ℚ) ^ m = (2 : ℚ) ^ k * (2 : ℚ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [h2m]
  push_cast
  field_simp

lemma inv1_eq_mk_one : (invOneSubPow ℚ 1).val = (mk 1 : U) := by
  refine PowerSeries.ext fun n => ?_
  rw [invOneSubPow_val_succ_eq_mk_add_choose]
  simp

lemma arg_sub_one : arg - 1 = C (2 : ℚ) * (X * (mk 1 : U)) := by
  have h1 := mk_one_mul_one_sub_eq_one ℚ
  calc arg - 1
      = (1 + X) * (mk 1 : U) - (mk 1 : U) * (1 - X) := by rw [arg, inv1_eq_mk_one, h1]
    _ = C (2 : ℚ) * (X * (mk 1 : U)) := by simp only [map_ofNat]; ring

lemma a_eq_targetSum (m : ℕ) : a m = targetSum m := by
  unfold a
  rw [P_expansion, map_sum, map_sum]
  have hterm : ∀ k ∈ range (m + 1),
      Polynomial.aeval arg
        (Polynomial.C ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 : ℚ) ^ k)⁻¹) *
          (Polynomial.X - Polynomial.C 1) ^ k) =
        C ((m.choose k : ℚ) * ((m + k).choose k : ℚ)) * (X ^ k * (mk 1 : U) ^ k) := by
    intro k _
    rw [map_mul, Polynomial.aeval_C, PowerSeries.algebraMap_apply, map_pow, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_one]
    rw [arg_sub_one, mul_pow, ← map_pow]
    have h2_ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    calc C ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 : ℚ) ^ k)⁻¹) *
            (C ((2 : ℚ) ^ k) * (X * (mk 1 : U)) ^ k)
        = C ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * (((2 : ℚ) ^ k)⁻¹ * (2 : ℚ) ^ k)) *
            (X ^ k * (mk 1 : U) ^ k) := by
            simp only [map_mul, mul_pow]; ring
      _ = C ((m.choose k : ℚ) * ((m + k).choose k : ℚ)) * (X ^ k * (mk 1 : U) ^ k) := by
            rw [inv_mul_cancel₀ h2_ne, mul_one]
  rw [Finset.sum_congr rfl fun k hk => by rw [hterm k hk]]
  rw [Finset.sum_range_succ']
  have h0 : coeff (m + 1)
      (C ((m.choose 0 : ℚ) * ((m + 0).choose 0 : ℚ)) * (X ^ 0 * (mk 1 : U) ^ 0)) = 0 := by
    simp
  rw [h0, add_zero]
  unfold targetSum
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  rw [coeff_C_mul, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  rw [if_pos (by omega), coeff_mk]
  have hidx : j + (m + 1 - (j + 1)) = m := by omega
  have hmj : m + (j + 1) = m + j + 1 := by omega
  rw [hidx, hmj]

theorem main : ∃ G : T, (1 - x - x * y - y * z - x * z - x * y * z) * G = 1 ∧
    ∀ m : ℕ, a m = coeff (m + 1) (coeff m (coeff m G)) ∧
      a m = coeff m (coeff (m + 1) (coeff m G)) := by
  refine ⟨G, denom_mul_G, fun m => ?_⟩
  rw [a_eq_targetSum, coeff_G_first, coeff_G_second]
  exact ⟨rfl, rfl⟩

end
end A352654Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352654.main :=
  A352654Proof.main
