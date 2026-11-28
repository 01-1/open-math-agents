import OMAStatements.S_oeis_a072134
import Mathlib

namespace OMA.S_oeis_a072134

lemma vf (k : ℕ) : v k = 6 * 3 ^ k - 1 := by
  induction k with
  | zero => simp [v]
  | succ k ih => simp only [v, ih, pow_succ]; ring

lemma a_odd (m : ℕ) : a (2 * m + 3) = 6 * 3 ^ m + 1 := by
  have h : (2 * m + 3) / 2 - 1 = m := by omega
  have h2 : (2 * m + 3) % 2 = 1 := by omega
  simp [a, h, h2, vf]
  ring

lemma a_even (m : ℕ) : a (2 * m + 4) = 18 * 3 ^ m - 1 := by
  have h : (2 * m + 4) / 2 - 1 = m + 1 := by omega
  have h2 : (2 * m + 4) % 2 = 0 := by omega
  simp [a, h, h2, vf, pow_succ]
  ring

lemma rec6 (n : ℕ) (hn : 5 < n) : a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3) := by
  obtain (⟨m, rfl⟩ | ⟨m, rfl⟩) : (∃ m, n = 2 * m + 6) ∨ ∃ m, n = 2 * m + 7 := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · left; exact ⟨k - 3, by omega⟩
    · right; exact ⟨k - 3, by omega⟩
  · have h1 : 2 * m + 6 - 1 = 2 * (m + 1) + 3 := by omega
    have h2 : 2 * m + 6 - 2 = 2 * m + 4 := by omega
    have h3 : 2 * m + 6 - 3 = 2 * m + 3 := by omega
    have h0 : 2 * m + 6 = 2 * (m + 1) + 4 := by omega
    rw [h1, h2, h3, h0, a_even, a_odd, a_even, a_odd]
    ring
  · have h1 : 2 * m + 7 - 1 = 2 * (m + 1) + 4 := by omega
    have h2 : 2 * m + 7 - 2 = 2 * (m + 1) + 3 := by omega
    have h3 : 2 * m + 7 - 3 = 2 * m + 4 := by omega
    have h0 : 2 * m + 7 = 2 * (m + 2) + 3 := by omega
    rw [h1, h2, h3, h0, a_odd, a_even, a_odd, a_even]
    ring

open PowerSeries in
lemma part1 : ((1+X)*(1-3*X^2)*mk a = (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ)) := by
  have c3 : (C (3:ℤ) : PowerSeries ℤ) = 3 := map_ofNat _ 3
  have c8 : (C (8:ℤ) : PowerSeries ℤ) = 8 := map_ofNat _ 8
  have c2 : (C (2:ℤ) : PowerSeries ℤ) = 2 := map_ofNat _ 2
  have c11 : (C (11:ℤ) : PowerSeries ℤ) = 11 := map_ofNat _ 11
  have c9 : (C (9:ℤ) : PowerSeries ℤ) = 9 := map_ofNat _ 9
  have e : ((1+X)*(1-3*X^2)*mk a : PowerSeries ℤ) =
      mk a * X ^ 0 + mk a * X ^ 1 - C 3 * (mk a * X ^ 2) - C 3 * (mk a * X ^ 3) := by
    rw [c3]; ring
  have e2 : (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) =
      C 3 * X ^ 0 + C 8 * X ^ 1 + C 2 * X ^ 2 - C 11 * X ^ 3 - C 9 * X ^ 4 - C 3 * X ^ 5 := by
    rw [c3, c8, c2, c11, c9]; ring
  have k3 : ∀ n, coeff n (3 : PowerSeries ℤ) = if n = 0 then 3 else 0 := by
    intro n; rw [← c3, coeff_C]
  have k8 : ∀ n, coeff n (8 : PowerSeries ℤ) = if n = 0 then 8 else 0 := by
    intro n; rw [← c8, coeff_C]
  have k2 : ∀ n, coeff n (2 : PowerSeries ℤ) = if n = 0 then 2 else 0 := by
    intro n; rw [← c2, coeff_C]
  have k11 : ∀ n, coeff n (11 : PowerSeries ℤ) = if n = 0 then 11 else 0 := by
    intro n; rw [← c11, coeff_C]
  have k9 : ∀ n, coeff n (9 : PowerSeries ℤ) = if n = 0 then 9 else 0 := by
    intro n; rw [← c9, coeff_C]
  rw [e, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk, ← c3, ← c8, ← c2, ← c11, ← c9, coeff_C]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [a, v]
  · have := rec6 n (by omega)
    have n0 : ¬ n = 0 := by omega
    have n1 : ¬ n = 1 := by omega
    have n2 : ¬ n = 2 := by omega
    have n3 : ¬ n = 3 := by omega
    have n4 : ¬ n = 4 := by omega
    have n5 : ¬ n = 5 := by omega
    have m1 : n - 1 ≠ 0 := by omega
    have m2 : n - 2 ≠ 0 := by omega
    have m3 : n - 3 ≠ 0 := by omega
    have m4 : n - 4 ≠ 0 := by omega
    have m5 : n - 5 ≠ 0 := by omega
    simp [n0, m1, m2, m3, m4, m5, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega]
    linarith

lemma closed (n : ℕ) (hn : 2 < n) : (a n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
        (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3) := by
  obtain (⟨m, rfl⟩ | ⟨m, rfl⟩) : (∃ m, n = 2 * m + 3) ∨ ∃ m, n = 2 * m + 4 := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · right; exact ⟨k - 2, by omega⟩
    · left; exact ⟨k - 1, by omega⟩
  · rw [a_odd]
    have : (((2 * m + 3 : ℕ) : ℝ) - 1) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast, pow_succ, pow_add, pow_mul]
    push_cast
    norm_num
    ring
  · rw [a_even]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (((2 * m + 4 : ℕ) : ℝ) - 1) / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    rw [this, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hp : ((-1:ℝ)) ^ (2 * m + 4) = 1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hp]
    have : (1:ℝ) - 1 + Real.sqrt 3 + 1 * Real.sqrt 3 = 2 * Real.sqrt 3 := by ring
    rw [this]
    have hc : ((18 * 3 ^ m - 1 : ℤ) : ℝ) = 18 * 3 ^ m - 1 := by push_cast; ring
    rw [hc]
    push_cast
    linear_combination (-2 * (3:ℝ) ^ (m + 1)) * h3

end OMA.S_oeis_a072134

theorem OMA.solution : type_of% @OMA.S_oeis_a072134.main :=
  ⟨OMA.S_oeis_a072134.part1, OMA.S_oeis_a072134.closed,
    fun n hn => OMA.S_oeis_a072134.rec6 n (by omega)⟩
