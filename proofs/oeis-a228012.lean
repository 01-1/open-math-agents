import OMAStatements.S_oeis_a228012
import Mathlib


/-!
Proof. For n >= 5 write n = 4q + r. Evaluating the two floor divisions in each residue class
gives 8 a(n) = 2n^2 + n(1 - S(n)) + 1 - S(n) - E(n), where S(n) = (-1)^n and E(n) = 0, -2, 0, 2
for n = 0, 1, 2, 3 mod 4. Since i (-i)^n - i i^n = -E(n), this is the closed form. With
S(m+1) = -S(m) and E(m+2) = -E(m), the factor (x-1)^3 (x+1)^2 (x^2+1) annihilates the
coefficients from degree 12 on; lower coefficients are checked directly.
-/

namespace OMA.P_oeis_a228012
open OMA.S_oeis_a228012 PowerSeries

def S (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1
def E (n : ℕ) : ℤ := if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0

theorem closedZ (n : ℕ) (hn : 5 ≤ n) :
    8 * (a n : ℤ) = 2 * (n : ℤ) ^ 2 + n * (1 - S n) + 1 - S n - E n := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show (4 * q + 0 + 1) / 2 = 2 * q by omega,
      show 2 * q * (4 * q + 0) + 1 = 2 * (4 * q * q) + 1 by ring, Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 0) % 2 = 0 by omega, show (4 * q + 0) % 4 = 0 by omega]
    push_cast; ring
  · rw [show (4 * q + 1 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 1) + 1 = 2 * (4 * q * q + 3 * q + 1) + 0 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 1) % 2 = 1 by omega, show (4 * q + 1) % 4 = 1 by omega]
    push_cast; ring
  · rw [show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 2) + 1 = 2 * (4 * q * q + 4 * q + 1) + 1 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 2) % 2 = 0 by omega, show (4 * q + 2) % 4 = 2 by omega]
    push_cast; ring
  · rw [show (4 * q + 3 + 1) / 2 = 2 * q + 2 by omega,
      show (2 * q + 2) * (4 * q + 3) + 1 = 2 * (4 * q * q + 7 * q + 3) + 1 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 3) % 2 = 1 by omega, show (4 * q + 3) % 4 = 3 by omega]
    push_cast; ring

theorem IE (n : ℕ) : Complex.I * (-Complex.I) ^ n - Complex.I * Complex.I ^ n = -(E n : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, h4]; norm_num
  rw [pow_add, pow_add, pow_mul, pow_mul, h4, h4', one_pow, one_mul, one_mul]
  have hE : E (4 * q + r) = E r := by unfold E; congr 1 <;> simp [Nat.add_mod]
  rw [hE]
  interval_cases r <;> simp [E, pow_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem SC (n : ℕ) : ((-1 : ℂ)) ^ n = (S n : ℂ) := by
  unfold S
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; simp
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]; simp

theorem closedC (n : ℕ) (hn : 5 ≤ n) : (a n : ℂ) = (1 - (-1) ^ n + Complex.I * (-Complex.I) ^ n -
      Complex.I * Complex.I ^ n + n - (-1) ^ n * n + 2 * (n : ℂ) ^ 2) / 8 := by
  have h := closedZ n hn
  have hc : 8 * (a n : ℂ) = 2 * (n : ℂ) ^ 2 + n * (1 - (S n : ℂ)) + 1 - (S n : ℂ) - (E n : ℂ) := by
    exact_mod_cast h
  have hI := IE n
  rw [SC n]
  generalize (-Complex.I) ^ n = u at hI ⊢
  generalize Complex.I ^ n = v at hI ⊢
  linear_combination (1 / 8 : ℂ) * hc - (1 / 8 : ℂ) * hI

theorem S1 (m : ℕ) : S (m + 1) = -S m := by unfold S; split_ifs <;> omega
theorem E2 (m : ℕ) : E (m + 2) = -E m := by unfold E; split_ifs <;> omega

theorem rec12 (m : ℕ) : -(a (m + 12) : ℤ) + a (m + 11) + a (m + 10) - a (m + 9) + a (m + 8) -
    a (m + 7) - a (m + 6) + a (m + 5) = 0 := by
  have h0 := closedZ (m + 5) (by omega)
  have h1 := closedZ (m + 5 + 1) (by omega)
  have h2 := closedZ (m + 5 + 2) (by omega)
  have h3 := closedZ (m + 5 + 1 + 2) (by omega)
  have h4 := closedZ (m + 5 + 2 + 2) (by omega)
  have h5 := closedZ (m + 5 + 1 + 2 + 2) (by omega)
  have h6 := closedZ (m + 5 + 2 + 2 + 2) (by omega)
  have h7 := closedZ (m + 5 + 1 + 2 + 2 + 2) (by omega)
  have s1 := S1 (m + 5)
  rw [E2 (m + 5 + 2 + 2), E2 (m + 5 + 2), E2 (m + 5)] at h6
  rw [E2 (m + 5 + 2), E2 (m + 5)] at h4
  rw [E2 (m + 5)] at h2
  rw [E2 (m + 5 + 1 + 2 + 2), E2 (m + 5 + 1 + 2), E2 (m + 5 + 1)] at h7
  rw [E2 (m + 5 + 1 + 2), E2 (m + 5 + 1)] at h5
  rw [E2 (m + 5 + 1)] at h3
  have sA : ∀ j : ℕ, S (m + 5 + j) = (-1) ^ j * S (m + 5) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, S1, ih, pow_succ]; ring
  rw [show m + 5 + 1 = m + 5 + 1 by rfl, sA 1] at h1
  rw [sA 2] at h2
  rw [show m + 5 + 1 + 2 = m + 5 + 3 by ring, sA 3] at h3
  rw [show m + 5 + 2 + 2 = m + 5 + 4 by ring, sA 4] at h4
  rw [show m + 5 + 1 + 2 + 2 = m + 5 + 5 by ring, sA 5] at h5
  rw [show m + 5 + 2 + 2 + 2 = m + 5 + 6 by ring, sA 6] at h6
  rw [show m + 5 + 1 + 2 + 2 + 2 = m + 5 + 7 by ring, sA 7] at h7
  rw [show m + 5 + 2 = m + 5 + 2 by rfl] at h2
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  rw [show m + 12 = m + 5 + 7 by ring, show m + 11 = m + 5 + 6 by ring,
    show m + 10 = m + 5 + 5 by ring, show m + 9 = m + 5 + 4 by ring, show m + 8 = m + 5 + 3 by ring,
    show m + 7 = m + 5 + 2 by ring, show m + 6 = m + 5 + 1 by ring]
  have : 8 * (-(a (m + 5 + 7) : ℤ) + a (m + 5 + 6) + a (m + 5 + 5) - a (m + 5 + 4) + a (m + 5 + 3) -
      a (m + 5 + 2) - a (m + 5 + 1) + a (m + 5)) = 0 := by
    linear_combination -h7 + h6 + h5 - h4 + h3 - h2 - h1 + h0
  omega

theorem tab : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 8 ∧ a 6 = 9 ∧ a 7 = 14 ∧
    a 8 = 16 ∧ a 9 = 23 ∧ a 10 = 25 ∧ a 11 = 33 := by decide

theorem gf : mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) := by
  have hD : ((X : ℤ⟦X⟧) - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1) =
      C (-1) * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2 + C (-1) * X ^ 3 + C 1 * X ^ 4 + C (-1) * X ^ 5 +
        C (-1) * X ^ 6 + C 1 * X ^ 7 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  have hR : (X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) : ℤ⟦X⟧) =
      C (-1) * X ^ 2 + C (-3) * X ^ 3 + C 1 * X ^ 6 + C 1 * X ^ 7 + C (-1) * X ^ 8 +
        C (-2) * X ^ 9 + C 1 * X ^ 11 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [hD, hR]
  ext n
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge 11 n with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have h := rec12 m
    simp only [show m + 12 ≠ 2 by omega, show m + 12 ≠ 3 by omega, show m + 12 ≠ 6 by omega,
      show m + 12 ≠ 7 by omega, show m + 12 ≠ 8 by omega, show m + 12 ≠ 9 by omega,
      show m + 12 ≠ 11 by omega, if_false,
      show 0 ≤ m + 12 by omega, show 1 ≤ m + 12 by omega, show 2 ≤ m + 12 by omega,
      show 3 ≤ m + 12 by omega, show 4 ≤ m + 12 by omega, show 5 ≤ m + 12 by omega,
      show 6 ≤ m + 12 by omega, show 7 ≤ m + 12 by omega, if_true,
      show m + 12 - 0 = m + 12 by omega, show m + 12 - 1 = m + 11 by omega,
      show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega,
      show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega,
      show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega]
    linarith
  · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := tab
    interval_cases n <;> simp [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

end OMA.P_oeis_a228012

theorem OMA.solution : type_of% @OMA.S_oeis_a228012.main :=
  ⟨OMA.P_oeis_a228012.closedC, OMA.P_oeis_a228012.gf⟩
