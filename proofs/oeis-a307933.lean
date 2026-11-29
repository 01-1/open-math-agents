import OMAStatements.S_oeis_a307933
import Mathlib

/-!
Proof of Barker's conjectures for A307933 (work in progress, local only).

Plan: every directed Hamiltonian path is a translate of one starting at 0, so the number of
directed Hamiltonian paths of the n-antiprism graph is 2n * e n, where e n counts those starting at
0. The combinatorial core is that e satisfies e k = e (k-1) + 2 e (k-2) + e (k-3) + 12 k - 16 for
k ≥ 6, with e 3 = 40, e 4 = 102, e 5 = 240. The rest is algebra, proved below.
-/

namespace OMA.S_oeis_a307933

open PowerSeries

/-- Hamiltonian paths of the n-antiprism graph starting at a fixed vertex (by the combinatorial core). -/
def e : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 40
  | 4 => 102
  | 5 => 240
  | (k + 6) => e (k + 5) + 2 * e (k + 4) + e (k + 3) + 12 * (k + 6) - 16

theorem e_rec (k : ℕ) (hk : 6 ≤ k) :
    (e k : ℤ) = e (k-1) + 2 * e (k-2) + e (k-3) + 12 * k - 16 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega, show j + 6 - 3 = j + 3 by omega]
  simp only [e]
  push_cast
  omega

/-- The combinatorial core (OPEN GAP): directed Hamiltonian paths number 2n * e n. -/
theorem hamPaths_ncard (n : ℕ) (hn : 3 ≤ n) : (hamPaths n).ncard = 2 * n * e n := by
  sorry

theorem a_eq (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = n * e n := by
  have h := hamPaths_ncard n hn
  unfold a
  rw [h, show 2 * n * e n = 2 * (n * e n) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

theorem e_shift (e : ℕ → ℤ)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ k : ℕ, e (k+6) = e (k+5) + 2*e (k+4) + e (k+3) + 12*((k:ℤ)+6) - 16 := by
  intro k
  have h := hE (k+6) (by omega)
  rw [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega, show k+6-3 = k+3 by omega] at h
  rw [h]; push_cast; ring

theorem barker_rec (a : ℕ → ℕ) (e : ℕ → ℤ) (ha : ∀ n, 3 ≤ n → (a n : ℤ) = n * e n)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 12 := ⟨n - 12, by omega⟩
  have hs := e_shift e hE
  rw [show N+12-1 = N+11 by omega, show N+12-2 = N+10 by omega, show N+12-3 = N+9 by omega,
    show N+12-4 = N+8 by omega, show N+12-5 = N+7 by omega, show N+12-6 = N+6 by omega,
    show N+12-7 = N+5 by omega, show N+12-8 = N+4 by omega, show N+12-9 = N+3 by omega]
  rw [ha (N+12) (by omega), ha (N+11) (by omega), ha (N+10) (by omega), ha (N+9) (by omega),
    ha (N+8) (by omega), ha (N+7) (by omega), ha (N+6) (by omega), ha (N+5) (by omega),
    ha (N+4) (by omega), ha (N+3) (by omega)]
  have h9 := hs (N+6); have h8 := hs (N+5); have h7 := hs (N+4); have h6 := hs (N+3)
  have h5 := hs (N+2); have h4 := hs (N+1); have h3 := hs N
  simp only [show N+6+6 = N+12 by omega, show N+6+5 = N+11 by omega, show N+6+4 = N+10 by omega,
    show N+6+3 = N+9 by omega, show N+5+6 = N+11 by omega, show N+5+5 = N+10 by omega,
    show N+5+4 = N+9 by omega, show N+5+3 = N+8 by omega, show N+4+6 = N+10 by omega,
    show N+4+5 = N+9 by omega, show N+4+4 = N+8 by omega, show N+4+3 = N+7 by omega,
    show N+3+6 = N+9 by omega, show N+3+5 = N+8 by omega, show N+3+4 = N+7 by omega,
    show N+3+3 = N+6 by omega, show N+2+6 = N+8 by omega, show N+2+5 = N+7 by omega,
    show N+2+4 = N+6 by omega, show N+2+3 = N+5 by omega, show N+1+6 = N+7 by omega,
    show N+1+5 = N+6 by omega, show N+1+4 = N+5 by omega, show N+1+3 = N+4 by omega] at *
  push_cast at *
  linear_combination ((N:ℤ) + 12) * h9 + (-4*(N:ℤ) - 43) * h8 + (4*(N:ℤ) + 41) * h7 + ((N:ℤ) + 3) * h6
    + (-2*((N:ℤ) + 7)) * h5 + (-(N:ℤ) - 2) * h4 + ((N:ℤ) + 3) * h3

theorem gf_test (A : PowerSeries ℚ) :
    A * ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      C (1:ℚ) * A + C (-5:ℚ) * (A * X^1) + C (6:ℚ) * (A * X^2) + C (4:ℚ) * (A * X^3)
      + C (-7:ℚ) * (A * X^4) + C (-5:ℚ) * (A * X^5) + C (5:ℚ) * (A * X^6) + C (3:ℚ) * (A * X^7)
      + C (-1:ℚ) * (A * X^8) + C (-1:ℚ) * (A * X^9) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem num_test :
    (2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) : PowerSeries ℚ) =
      C (120:ℚ) * X^3 + C (-192:ℚ) * X^4 + C (-120:ℚ) * X^5 + C (168:ℚ) * X^6 + C (122:ℚ) * X^7
      + C (-146:ℚ) * X^8 + C (-82:ℚ) * X^9 + C (30:ℚ) * X^10 + C (28:ℚ) * X^11 := by
  simp only [map_neg, map_ofNat]
  ring


theorem barker_gf (a : ℕ → ℕ)
    (hrec : ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9))
    (h3 : a 3 = 120) (h4 : a 4 = 408) (h5 : a 5 = 1200) (h6 : a 6 = 3240) (h7 : a 7 = 8330)
    (h8 : a 8 = 20720) (h9 : a 9 = 50418) (h10 : a 10 = 120760) (h11 : a 11 = 285846) :
    (PowerSeries.mk fun n => if 3 ≤ n then (a n : ℚ) else 0) *
        ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) := by
  rw [gf_test, num_test]
  ext k
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 12
  · interval_cases k <;> simp [h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · push Not at hk
    have hr := congrArg (Int.cast : ℤ → ℚ) (hrec k (by omega))
    push_cast at hr
    simp only [coeff_C, Nat.sub_eq_zero_iff_le, (by omega : 1 ≤ k), (by omega : 2 ≤ k), (by omega : 3 ≤ k), (by omega : 4 ≤ k),
      (by omega : 5 ≤ k), (by omega : 6 ≤ k), (by omega : 7 ≤ k), (by omega : 8 ≤ k), (by omega : 9 ≤ k),
      (by omega : 10 ≤ k), (by omega : 11 ≤ k),
      (by omega : 3 ≤ k - 1), (by omega : 3 ≤ k - 2), (by omega : 3 ≤ k - 3), (by omega : 3 ≤ k - 4),
      (by omega : 3 ≤ k - 5), (by omega : 3 ≤ k - 6), (by omega : 3 ≤ k - 7), (by omega : 3 ≤ k - 8),
      (by omega : 3 ≤ k - 9), (by omega : ¬ k ≤ 3), (by omega : ¬ k ≤ 4), (by omega : ¬ k ≤ 5),
      (by omega : ¬ k ≤ 6), (by omega : ¬ k ≤ 7), (by omega : ¬ k ≤ 8), (by omega : ¬ k ≤ 9),
      (by omega : ¬ k ≤ 10), (by omega : ¬ k ≤ 11), if_true, if_false]
    split_ifs <;> first | omega | linarith

theorem a_vals : a 3 = 120 ∧ a 4 = 408 ∧ a 5 = 1200 ∧ a 6 = 3240 ∧ a 7 = 8330 ∧ a 8 = 20720 ∧
    a 9 = 50418 ∧ a 10 = 120760 ∧ a 11 = 285846 := by
  have v : ∀ n, 3 ≤ n → a n = n * e n := fun n hn => by exact_mod_cast a_eq n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [v _ (by norm_num)]; simp [e])

end OMA.S_oeis_a307933

open OMA.S_oeis_a307933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307933.main := by
  have hrec := barker_rec a (fun n => (e n : ℤ)) a_eq e_rec
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := a_vals
  exact ⟨barker_gf a hrec h3 h4 h5 h6 h7 h8 h9 h10 h11, hrec⟩
