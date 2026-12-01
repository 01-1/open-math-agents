import OMAStatements.S_mo_425004
import Mathlib

open OMA.S_mo_425004 Filter Finset
open scoped BigOperators Topology

namespace OMA.P_mo_425004

private def B (j n : ℕ) : ℝ :=
  (Nat.choose (n + j) j : ℝ) * (Nat.choose n j : ℝ)

private noncomputable def H (r : ℕ) : ℝ :=
  ∑ i ∈ range r, (((i : ℝ) + 1) ^ 3)⁻¹

private def U (m n : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), B j m * B j n

private noncomputable def W (m n : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), H j * B j m * B j n

private noncomputable def V (m n : ℕ) : ℝ :=
  H n * U m n - W m n

private def aPoly (K x : ℝ) : ℝ :=
  (2 * x - 1) * (x * (x - 1) + K ^ 2 + (K - 1) ^ 2)

private lemma H_zero : H 0 = 0 := by simp [H]

private lemma H_succ (r : ℕ) : H (r + 1) = H r + (((r : ℝ) + 1) ^ 3)⁻¹ := by
  simp [H, sum_range_succ]

private lemma B_zero (n : ℕ) : B 0 n = 1 := by simp [B]

private lemma B_eq_zero_of_lt {j n : ℕ} (h : n < j) : B j n = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt h]

private lemma B_pos_of_le {j n : ℕ} (h : j ≤ n) : 0 < B j n := by
  unfold B
  have h1 : 0 < Nat.choose (n + j) j := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose n j := Nat.choose_pos h
  positivity

private lemma B_nonneg (j n : ℕ) : 0 ≤ B j n := by
  unfold B; positivity

private lemma choose_add_mul (n j : ℕ) :
    (n + 1) * Nat.choose (n + j + 1) j = (n + j + 1) * Nat.choose (n + j) j := by
  have h1 : Nat.choose (n + j + 1) (n + 1) * (n + 1) = (n + j + 1) * Nat.choose (n + j) n := by
    have := Nat.add_one_mul_choose_eq (n + j) n
    linarith
  have hs1 : Nat.choose (n + j + 1) (n + 1) = Nat.choose (n + j + 1) j := by
    rw [← Nat.choose_symm (by omega : n + 1 ≤ n + j + 1)]
    congr 1; omega
  have hs2 : Nat.choose (n + j) n = Nat.choose (n + j) j := by
    rw [← Nat.choose_symm (by omega : n ≤ n + j)]
    congr 1; omega
  rw [hs1, hs2] at h1
  linarith

private lemma choose_succ_mul_sub {n j : ℕ} (h : j ≤ n) :
    Nat.choose (n + 1) j * (n + 1 - j) = (n + 1) * Nat.choose n j := by
  have h1 : Nat.choose (n + 1) (n + 1 - j) * (n + 1 - j) = (n + 1) * Nat.choose n (n - j) := by
    have hsub : n + 1 - j = (n - j) + 1 := by omega
    rw [hsub]
    have := Nat.add_one_mul_choose_eq n (n - j)
    linarith
  have hs1 : Nat.choose (n + 1) (n + 1 - j) = Nat.choose (n + 1) j := by
    rw [← Nat.choose_symm (by omega : j ≤ n + 1)]
  have hs2 : Nat.choose n (n - j) = Nat.choose n j := by
    rw [← Nat.choose_symm h]
  rw [hs1, hs2] at h1
  exact h1

private lemma B_succ_same (j n : ℕ) :
    ((j : ℝ) + 1) ^ 2 * B (j + 1) n = ((n : ℝ) + j + 1) * ((n : ℝ) - j) * B j n := by
  by_cases h : j < n
  · have h1 : Nat.choose (n + (j + 1)) (j + 1) * (j + 1) =
        (n + j + 1) * Nat.choose (n + j) j := by
      rw [show n + (j + 1) = (n + j) + 1 by omega]
      have := Nat.add_one_mul_choose_eq (n + j) j
      linarith
    have h2 : Nat.choose n (j + 1) * (j + 1) = Nat.choose n j * (n - j) :=
      Nat.choose_succ_right_eq n j
    have h1r : (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1) =
        ((n : ℝ) + j + 1) * (Nat.choose (n + j) j : ℝ) := by exact_mod_cast h1
    have h2r : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose n j : ℝ) * ((n : ℝ) - j) := by
      have := congr_arg (fun x : ℕ => (x : ℝ)) h2
      push_cast [Nat.cast_sub h.le] at this
      exact this
    unfold B
    calc
      ((j : ℝ) + 1) ^ 2 * ((Nat.choose (n + (j + 1)) (j + 1) : ℝ) * (Nat.choose n (j + 1) : ℝ))
        = ((Nat.choose (n + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            ((Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
      _ = (((n : ℝ) + j + 1) * (Nat.choose (n + j) j : ℝ)) *
            ((Nat.choose n j : ℝ) * ((n : ℝ) - j)) := by rw [h1r, h2r]
      _ = ((n : ℝ) + j + 1) * ((n : ℝ) - j) *
            ((Nat.choose (n + j) j : ℝ) * (Nat.choose n j : ℝ)) := by ring
  · have hle : n ≤ j := not_lt.1 h
    rw [B_eq_zero_of_lt (by omega : n < j + 1), mul_zero]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · ring
    · rw [B_eq_zero_of_lt hlt, mul_zero]

private lemma B_succ_succ (j n : ℕ) :
    ((j : ℝ) + 1) ^ 2 * B (j + 1) (n + 1) = ((n : ℝ) + j + 2) * ((n : ℝ) + j + 1) * B j n := by
  have h1 : Nat.choose ((n + 1) + (j + 1)) (j + 1) * (j + 1) =
      (n + j + 2) * Nat.choose (n + j + 1) j := by
    rw [show (n + 1) + (j + 1) = (n + j + 1) + 1 by omega]
    have := Nat.add_one_mul_choose_eq (n + j + 1) j
    linarith
  have h2 : Nat.choose (n + 1) (j + 1) * (j + 1) = (n + 1) * Nat.choose n j := by
    have := Nat.add_one_mul_choose_eq n j
    linarith
  have h3 : (n + 1) * Nat.choose (n + j + 1) j = (n + j + 1) * Nat.choose (n + j) j :=
    choose_add_mul n j
  have h1r : (Nat.choose ((n + 1) + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1) =
      ((n : ℝ) + j + 2) * (Nat.choose (n + j + 1) j : ℝ) := by exact_mod_cast h1
  have h2r : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
      ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by exact_mod_cast h2
  have h3r : ((n : ℝ) + 1) * (Nat.choose (n + j + 1) j : ℝ) =
      ((n : ℝ) + j + 1) * (Nat.choose (n + j) j : ℝ) := by exact_mod_cast h3
  unfold B
  calc
    ((j : ℝ) + 1) ^ 2 * ((Nat.choose ((n + 1) + (j + 1)) (j + 1) : ℝ) *
        (Nat.choose (n + 1) (j + 1) : ℝ))
      = ((Nat.choose ((n + 1) + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1)) *
          ((Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
    _ = (((n : ℝ) + j + 2) * (Nat.choose (n + j + 1) j : ℝ)) *
          (((n : ℝ) + 1) * (Nat.choose n j : ℝ)) := by rw [h1r, h2r]
    _ = ((n : ℝ) + j + 2) * (((n : ℝ) + 1) * (Nat.choose (n + j + 1) j : ℝ)) *
          (Nat.choose n j : ℝ) := by ring
    _ = ((n : ℝ) + j + 2) * (((n : ℝ) + j + 1) * (Nat.choose (n + j) j : ℝ)) *
          (Nat.choose n j : ℝ) := by rw [h3r]
    _ = ((n : ℝ) + j + 2) * ((n : ℝ) + j + 1) *
          ((Nat.choose (n + j) j : ℝ) * (Nat.choose n j : ℝ)) := by ring

private lemma B_succ_pred (j n : ℕ) :
    ((j : ℝ) + 1) ^ 2 * B (j + 1) n =
      ((n : ℝ) + 1 - j) * ((n : ℝ) - j) * B j (n + 1) := by
  by_cases h : j < n
  · have h1 : Nat.choose (n + (j + 1)) (j + 1) * (j + 1) =
        Nat.choose (n + j + 1) j * (n + 1) := by
      have := Nat.choose_succ_right_eq (n + j + 1) j
      have heq : n + j + 1 - j = n + 1 := by omega
      rw [heq] at this
      simpa [show n + (j + 1) = n + j + 1 by omega] using this
    have h2 : Nat.choose n (j + 1) * (j + 1) = Nat.choose n j * (n - j) :=
      Nat.choose_succ_right_eq n j
    have h3 : Nat.choose (n + 1) j * (n + 1 - j) = (n + 1) * Nat.choose n j :=
      choose_succ_mul_sub h.le
    have h1r : (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose (n + 1 + j) j : ℝ) * ((n : ℝ) + 1) := by
      have : n + j + 1 = n + 1 + j := by omega
      rw [this] at h1
      exact_mod_cast h1
    have h2r : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose n j : ℝ) * ((n : ℝ) - j) := by
      have := congr_arg (fun x : ℕ => (x : ℝ)) h2
      push_cast [Nat.cast_sub h.le] at this
      exact this
    have h3r : (Nat.choose (n + 1) j : ℝ) * ((n : ℝ) + 1 - j) =
        ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by
      have := congr_arg (fun x : ℕ => (x : ℝ)) h3
      have hle1 : j ≤ n + 1 := by omega
      push_cast [Nat.cast_sub hle1] at this
      exact this
    unfold B
    calc
      ((j : ℝ) + 1) ^ 2 * ((Nat.choose (n + (j + 1)) (j + 1) : ℝ) * (Nat.choose n (j + 1) : ℝ))
        = ((Nat.choose (n + (j + 1)) (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            ((Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
      _ = ((Nat.choose (n + 1 + j) j : ℝ) * ((n : ℝ) + 1)) *
            ((Nat.choose n j : ℝ) * ((n : ℝ) - j)) := by rw [h1r, h2r]
      _ = (Nat.choose (n + 1 + j) j : ℝ) * (((n : ℝ) + 1) * (Nat.choose n j : ℝ)) *
            ((n : ℝ) - j) := by ring
      _ = (Nat.choose (n + 1 + j) j : ℝ) * ((Nat.choose (n + 1) j : ℝ) * ((n : ℝ) + 1 - j)) *
            ((n : ℝ) - j) := by rw [← h3r]
      _ = ((n : ℝ) + 1 - j) * ((n : ℝ) - j) *
            ((Nat.choose (n + 1 + j) j : ℝ) * (Nat.choose (n + 1) j : ℝ)) := by ring
  · have hle : n ≤ j := not_lt.1 h
    rw [B_eq_zero_of_lt (by omega : n < j + 1), mul_zero]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
      · have : (n : ℝ) + 1 = (j : ℝ) := by exact_mod_cast heq
        rw [this]; ring
      · rw [B_eq_zero_of_lt hlt2, mul_zero]

private lemma mul_B (j m : ℕ) :
    2 * (m : ℝ) * ((m : ℝ) + 1) * B j m =
      2 * (j : ℝ) * ((j : ℝ) + 1) * B j m + 2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m := by
  have h := B_succ_same j m
  linarith

private lemma D_B_zero (n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * B 0 (n + 2) -
      (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B 0 (n + 1) +
      ((n : ℝ) + 1) ^ 3 * B 0 n = 0 := by
  simp only [B_zero]; ring

private lemma D_B_succ (j n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * B (j + 1) (n + 2) -
      (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B (j + 1) (n + 1) +
      ((n : ℝ) + 1) ^ 3 * B (j + 1) n =
    (2 * ((n : ℝ) + 2) - 1) *
      (2 * ((j : ℝ) + 1) ^ 2 * B j (n + 1) +
        2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * B (j + 1) (n + 1)) := by
  have hj1 : ((j : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hj1
  have h1 := B_succ_succ j (n + 1)
  have h2 := B_succ_same j (n + 1)
  have h3 := B_succ_pred j n
  push_cast at h1 h2 h3
  calc
    ((j : ℝ) + 1) ^ 2 *
      (((n : ℝ) + 2) ^ 3 * B (j + 1) (n + 2) -
        (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B (j + 1) (n + 1) +
        ((n : ℝ) + 1) ^ 3 * B (j + 1) n)
      = ((n : ℝ) + 2) ^ 3 * (((j : ℝ) + 1) ^ 2 * B (j + 1) (n + 2)) -
        (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) *
          (((j : ℝ) + 1) ^ 2 * B (j + 1) (n + 1)) +
        ((n : ℝ) + 1) ^ 3 * (((j : ℝ) + 1) ^ 2 * B (j + 1) n) := by ring
    _ = ((n : ℝ) + 2) ^ 3 * (((n : ℝ) + 1 + j + 2) * ((n : ℝ) + 1 + j + 1) * B j (n + 1)) -
        (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) *
          (((n : ℝ) + 1 + j + 1) * ((n : ℝ) + 1 - j) * B j (n + 1)) +
        ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1 - j) * ((n : ℝ) - j) * B j (n + 1)) := by
          rw [h1, h2, h3]
    _ = (2 * ((n : ℝ) + 2) - 1) *
          (2 * ((j : ℝ) + 1) ^ 4 * B j (n + 1) +
            2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) *
              (((n : ℝ) + 1 + j + 1) * ((n : ℝ) + 1 - j) * B j (n + 1))) := by ring
    _ = (2 * ((n : ℝ) + 2) - 1) *
          (2 * ((j : ℝ) + 1) ^ 4 * B j (n + 1) +
            2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * (((j : ℝ) + 1) ^ 2 * B (j + 1) (n + 1))) := by
          rw [← h2]
    _ = ((j : ℝ) + 1) ^ 2 *
          ((2 * ((n : ℝ) + 2) - 1) *
            (2 * ((j : ℝ) + 1) ^ 2 * B j (n + 1) +
              2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * B (j + 1) (n + 1))) := by ring

private lemma diff_B_succ (j n : ℕ) :
    B (j + 1) (n + 2) - B (j + 1) n =
      (2 * (2 * ((n : ℝ) + 2) - 1) / ((j : ℝ) + 1)) * B j (n + 1) := by
  have hj1 : ((j : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hj1
  have h1 := B_succ_succ j (n + 1)
  have h3 := B_succ_pred j n
  push_cast at h1 h3
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  calc
    ((j : ℝ) + 1) ^ 2 * (B (j + 1) (n + 2) - B (j + 1) n)
      = ((j : ℝ) + 1) ^ 2 * B (j + 1) (n + 2) - ((j : ℝ) + 1) ^ 2 * B (j + 1) n := by ring
    _ = ((n : ℝ) + 1 + j + 2) * ((n : ℝ) + 1 + j + 1) * B j (n + 1) -
          ((n : ℝ) + 1 - j) * ((n : ℝ) - j) * B j (n + 1) := by rw [h1, h3]
    _ = 2 * ((j : ℝ) + 1) * (2 * ((n : ℝ) + 2) - 1) * B j (n + 1) := by ring
    _ = ((j : ℝ) + 1) ^ 2 * ((2 * (2 * ((n : ℝ) + 2) - 1) / ((j : ℝ) + 1)) * B j (n + 1)) := by
          field_simp

private lemma aPoly_split (m n : ℕ) :
    aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) =
      (2 * ((n : ℝ) + 2) - 1) * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) +
      (2 * ((n : ℝ) + 2) - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  unfold aPoly; ring

private lemma rec_U (m n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * U m (n + 2) - aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * U m (n + 1) +
      ((n : ℝ) + 1) ^ 3 * U m n = 0 := by
  rw [aPoly_split]
  set c : ℝ := 2 * ((n : ℝ) + 2) - 1
  have hD : ((n : ℝ) + 2) ^ 3 * U m (n + 2) -
      c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * U m (n + 1) + ((n : ℝ) + 1) ^ 3 * U m n =
      ∑ j ∈ range (m + 1), B j m *
        (((n : ℝ) + 2) ^ 3 * B j (n + 2) -
          c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B j (n + 1) + ((n : ℝ) + 1) ^ 3 * B j n) := by
    unfold U
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  have hM : c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * U m (n + 1) =
      c * ∑ j ∈ range (m + 1),
        (2 * (j : ℝ) * ((j : ℝ) + 1) * B j m + 2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) *
          B j (n + 1) := by
    unfold U
    simp_rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hm := mul_B j m
    calc
      c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * (B j m * B j (n + 1))
        = c * ((2 * (m : ℝ) * ((m : ℝ) + 1) * B j m) * B j (n + 1)) := by ring
      _ = c * ((2 * (j : ℝ) * ((j : ℝ) + 1) * B j m +
            2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) * B j (n + 1)) := by rw [hm]
  have h1 :
      ∑ j ∈ range (m + 1), B j m *
        (((n : ℝ) + 2) ^ 3 * B j (n + 2) -
          c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B j (n + 1) + ((n : ℝ) + 1) ^ 3 * B j n) =
      c * ((∑ k ∈ range m, 2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1)) +
        ∑ k ∈ range m, 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1)) := by
    rw [sum_range_succ']
    dsimp only [c]
    rw [D_B_zero, mul_zero, add_zero]
    simp_rw [D_B_succ, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  have h2 :
      ∑ j ∈ range (m + 1),
        (2 * (j : ℝ) * ((j : ℝ) + 1) * B j m + 2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) *
          B j (n + 1) =
      (∑ k ∈ range m, 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1)) +
        ∑ k ∈ range m, 2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1) := by
    simp_rw [add_mul, sum_add_distrib]
    congr 1
    · rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => by push_cast; ring
    · rw [sum_range_succ, B_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero]
  have hdiff : ((n : ℝ) + 2) ^ 3 * U m (n + 2) -
      (c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) + c * (2 * (m : ℝ) * ((m : ℝ) + 1))) *
        U m (n + 1) + ((n : ℝ) + 1) ^ 3 * U m n =
      (((n : ℝ) + 2) ^ 3 * U m (n + 2) - c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * U m (n + 1) +
        ((n : ℝ) + 1) ^ 3 * U m n) -
      c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * U m (n + 1) := by ring
  rw [hdiff, hD, hM, h1, h2]
  ring

private lemma rec_W (m n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * W m (n + 2) - aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * W m (n + 1) +
      ((n : ℝ) + 1) ^ 3 * W m n = U m (n + 2) - U m n := by
  rw [aPoly_split]
  set c : ℝ := 2 * ((n : ℝ) + 2) - 1
  have hD : ((n : ℝ) + 2) ^ 3 * W m (n + 2) -
      c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * W m (n + 1) + ((n : ℝ) + 1) ^ 3 * W m n =
      ∑ j ∈ range (m + 1), H j * B j m *
        (((n : ℝ) + 2) ^ 3 * B j (n + 2) -
          c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B j (n + 1) + ((n : ℝ) + 1) ^ 3 * B j n) := by
    unfold W
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  have hM : c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * W m (n + 1) =
      c * ∑ j ∈ range (m + 1),
        H j * (2 * (j : ℝ) * ((j : ℝ) + 1) * B j m + 2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) *
          B j (n + 1) := by
    unfold W
    simp_rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hm := mul_B j m
    calc
      c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * (H j * B j m * B j (n + 1))
        = c * (H j * (2 * (m : ℝ) * ((m : ℝ) + 1) * B j m) * B j (n + 1)) := by ring
      _ = c * (H j * (2 * (j : ℝ) * ((j : ℝ) + 1) * B j m +
            2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) * B j (n + 1)) := by rw [hm]
  have h1 :
      ∑ j ∈ range (m + 1), H j * B j m *
        (((n : ℝ) + 2) ^ 3 * B j (n + 2) -
          c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * B j (n + 1) + ((n : ℝ) + 1) ^ 3 * B j n) =
      c * ((∑ k ∈ range m, H (k + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) +
        ∑ k ∈ range m,
          H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) := by
    rw [sum_range_succ']
    dsimp only [c]
    rw [D_B_zero, mul_zero, add_zero]
    simp_rw [D_B_succ, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  have h2 :
      ∑ j ∈ range (m + 1),
        H j * (2 * (j : ℝ) * ((j : ℝ) + 1) * B j m + 2 * ((j : ℝ) + 1) ^ 2 * B (j + 1) m) *
          B j (n + 1) =
      (∑ k ∈ range m,
          H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) +
        ∑ k ∈ range m, H k * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1)) := by
    simp_rw [mul_add, add_mul, sum_add_distrib]
    congr 1
    · rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => by push_cast; ring
    · rw [sum_range_succ, B_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, mul_zero, zero_mul,
        add_zero]
      refine sum_congr rfl fun k _ => by ring
  have hdiff : ((n : ℝ) + 2) ^ 3 * W m (n + 2) -
      (c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) + c * (2 * (m : ℝ) * ((m : ℝ) + 1))) *
        W m (n + 1) + ((n : ℝ) + 1) ^ 3 * W m n =
      (((n : ℝ) + 2) ^ 3 * W m (n + 2) - c * (((n : ℝ) + 2) * ((n : ℝ) + 1) + 1) * W m (n + 1) +
        ((n : ℝ) + 1) ^ 3 * W m n) -
      c * (2 * (m : ℝ) * ((m : ℝ) + 1)) * W m (n + 1) := by ring
  rw [hdiff, hD, hM, h1, h2]
  have hsub :
      c * ((∑ k ∈ range m, H (k + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) +
        ∑ k ∈ range m,
          H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) -
      c * ((∑ k ∈ range m,
          H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) +
        ∑ k ∈ range m, H k * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) =
      ∑ k ∈ range m, B (k + 1) m * (B (k + 1) (n + 2) - B (k + 1) n) := by
    have hsimp :
        c * ((∑ k ∈ range m, H (k + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) +
          ∑ k ∈ range m,
            H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) -
        c * ((∑ k ∈ range m,
            H (k + 1) * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * B (k + 1) m * B (k + 1) (n + 1))) +
          ∑ k ∈ range m, H k * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) =
        c * ((∑ k ∈ range m, H (k + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) -
          ∑ k ∈ range m, H k * (2 * ((k : ℝ) + 1) ^ 2 * B (k + 1) m * B k (n + 1))) := by ring
    rw [hsimp, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [diff_B_succ k n, H_succ k]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hsub]
  unfold U
  rw [← sum_sub_distrib, sum_range_succ']
  simp only [B_zero, sub_self, add_zero]
  refine sum_congr rfl fun k _ => by ring

private lemma rec_V (m n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * V m (n + 2) - aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * V m (n + 1) +
      ((n : ℝ) + 1) ^ 3 * V m n = 0 := by
  unfold V
  have hU := rec_U m n
  have hW := rec_W m n
  have hH2 : H (n + 2) = H (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using H_succ (n + 1)
  have hH1 : H (n + 1) = H n + (((n : ℝ) + 1) ^ 3)⁻¹ := H_succ n
  have h1 : ((n : ℝ) + 2) ^ 3 ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  have hstep :
      ((n : ℝ) + 2) ^ 3 * (H (n + 2) * U m (n + 2)) -
        aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (H (n + 1) * U m (n + 1)) +
        ((n : ℝ) + 1) ^ 3 * (H n * U m n) =
      H (n + 1) * (((n : ℝ) + 2) ^ 3 * U m (n + 2) -
        aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * U m (n + 1) + ((n : ℝ) + 1) ^ 3 * U m n) +
      (U m (n + 2) - U m n) := by
    rw [hH2, show H n = H (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ by linarith [hH1]]
    field_simp
    ring
  calc
    ((n : ℝ) + 2) ^ 3 * (H (n + 2) * U m (n + 2) - W m (n + 2)) -
        aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (H (n + 1) * U m (n + 1) - W m (n + 1)) +
        ((n : ℝ) + 1) ^ 3 * (H n * U m n - W m n)
      = (((n : ℝ) + 2) ^ 3 * (H (n + 2) * U m (n + 2)) -
          aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (H (n + 1) * U m (n + 1)) +
          ((n : ℝ) + 1) ^ 3 * (H n * U m n)) -
        (((n : ℝ) + 2) ^ 3 * W m (n + 2) -
          aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * W m (n + 1) +
          ((n : ℝ) + 1) ^ 3 * W m n) := by ring
    _ = 0 := by rw [hstep, hU, hW]; ring

private lemma parts_eq (m : ℕ) (n : ℕ) :
    parts (aPoly ((m : ℝ) + 1)) n =
      ((n.factorial : ℝ) ^ 3 * U m n, (n.factorial : ℝ) ^ 3 * V m n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [parts, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul]
      have hU0 : U m 0 = 1 := by
        unfold U
        rw [sum_range_succ']
        simp only [B_zero, mul_one]
        have hsum0 : ∑ k ∈ range m, B (k + 1) m * B (k + 1) 0 = 0 :=
          sum_eq_zero fun k _ => by rw [B_eq_zero_of_lt (Nat.succ_pos k), mul_zero]
        rw [hsum0, zero_add]
      have hW0 : W m 0 = 0 := by
        unfold W
        rw [sum_range_succ']
        simp only [H_zero, zero_mul, add_zero]
        exact sum_eq_zero fun k _ => by rw [B_eq_zero_of_lt (Nat.succ_pos k), mul_zero]
      simp [V, H_zero, hU0, hW0]
    | 1 =>
      simp only [parts, Nat.factorial_one, Nat.cast_one, one_pow, one_mul]
      have hU1 : U m 1 = aPoly ((m : ℝ) + 1) 1 := by
        unfold U aPoly
        cases m with
        | zero => simp [B]; norm_num
        | succ m' =>
          rw [sum_range_succ', sum_range_succ']
          have hrest : ∑ k ∈ range m', B (k + 2) (m' + 1) * B (k + 2) 1 = 0 :=
            sum_eq_zero fun k _ => by rw [B_eq_zero_of_lt (by omega : 1 < k + 2), mul_zero]
          rw [hrest, zero_add]
          simp only [B, Nat.add_zero, Nat.zero_add, Nat.choose_zero_right, Nat.choose_self]
          rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]
          push_cast
          ring
      have hV1 : V m 1 = 1 := by
        unfold V W U
        have hH1 : H 1 = 1 := by simp [H]
        rw [hH1, one_mul]
        cases m with
        | zero => simp [H_zero, B]
        | succ m' =>
          rw [← sum_sub_distrib, sum_range_succ', sum_range_succ']
          have hrest : ∑ k ∈ range m',
              (B (k + 2) (m' + 1) * B (k + 2) 1 -
                H (k + 2) * B (k + 2) (m' + 1) * B (k + 2) 1) = 0 :=
            sum_eq_zero fun k _ => by rw [B_eq_zero_of_lt (by omega : 1 < k + 2)]; ring
          rw [hrest, zero_add, hH1, H_zero]
          simp [B]
      rw [hU1, hV1]
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      simp only [parts, ih1, ih0]
      have hfac2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : ((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 3 =
          ((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 := by
        rw [hfac1]; ring
      have hU := rec_U m n
      have hV := rec_V m n
      ext <;> dsimp only
      · rw [hfac2]
        calc
          aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * U m (n + 1)) -
              ((n : ℝ) + 1) ^ 6 * ((n.factorial : ℝ) ^ 3 * U m n)
            = aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * U m (n + 1)) -
                (((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 3) * U m n := by ring
          _ = aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * U m (n + 1)) -
                (((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3) * U m n := by rw [hpow]
          _ = ((n + 1).factorial : ℝ) ^ 3 *
                (aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * U m (n + 1) -
                  ((n : ℝ) + 1) ^ 3 * U m n) := by ring
          _ = ((n + 1).factorial : ℝ) ^ 3 * (((n : ℝ) + 2) ^ 3 * U m (n + 2)) := by
                congr 1; linarith
          _ = (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) ^ 3 * U m (n + 2) := by ring
      · rw [hfac2]
        calc
          aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * V m (n + 1)) -
              ((n : ℝ) + 1) ^ 6 * ((n.factorial : ℝ) ^ 3 * V m n)
            = aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * V m (n + 1)) -
                (((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 3) * V m n := by ring
          _ = aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * V m (n + 1)) -
                (((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3) * V m n := by rw [hpow]
          _ = ((n + 1).factorial : ℝ) ^ 3 *
                (aPoly ((m : ℝ) + 1) ((n : ℝ) + 2) * V m (n + 1) -
                  ((n : ℝ) + 1) ^ 3 * V m n) := by ring
          _ = ((n + 1).factorial : ℝ) ^ 3 * (((n : ℝ) + 2) ^ 3 * V m (n + 2)) := by
                congr 1; linarith
          _ = (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) ^ 3 * V m (n + 2) := by ring

private lemma tendsto_B_div (j m : ℕ) (hjm : j < m) :
    Tendsto (fun n : ℕ => B j n / B m n) atTop (𝓝 0) := by
  have hstep : ∀ i : ℕ, Tendsto (fun n : ℕ => B i n / B (i + 1) n) atTop (𝓝 0) := by
    intro i
    have h0 : Tendsto (fun n : ℕ => ((i : ℝ) + 1) ^ 2 / (((n : ℝ) + i + 1) * ((n : ℝ) - i)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + i + 1) * ((n : ℝ) - i)) atTop atTop := by
        have ha : Tendsto (fun n : ℕ => (n : ℝ) + i + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        have hb : Tendsto (fun n : ℕ => (n : ℝ) - i) atTop atTop := by
          simpa [sub_eq_add_neg] using
            tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(i : ℝ)))
        exact ha.atTop_mul_atTop₀ hb
      exact tendsto_const_nhds.div_atTop h1
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hBi1 : 0 < B (i + 1) n := B_pos_of_le hn
    have hsub : (0 : ℝ) < (n : ℝ) - i := by
      have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hadd : (0 : ℝ) < (n : ℝ) + i + 1 := by positivity
    have hrel := B_succ_same i n
    rw [div_eq_div_iff (by positivity) hBi1.ne']
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjm
  clear hjm
  induction d with
  | zero => exact hstep j
  | succ d ih =>
    have hprod : Tendsto (fun n : ℕ => (B j n / B (j + d + 1) n) *
        (B (j + d + 1) n / B (j + d + 2) n)) atTop (𝓝 (0 * 0)) :=
      ih.mul (hstep (j + d + 1))
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (j + d + 2)] with n hn
    have hpos : B (j + d + 1) n ≠ 0 := (B_pos_of_le (by omega)).ne'
    have heq : j + (d + 1) + 1 = j + d + 2 := by omega
    rw [heq]
    field_simp

private lemma summable_inv_cube :
    Summable fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹ := by
  have h3 : Summable fun n : ℕ => ((n : ℝ) ^ 3)⁻¹ :=
    Real.summable_nat_pow_inv.2 (by norm_num)
  have hshift : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
    (summable_nat_add_iff 1).2 h3
  simpa [Nat.cast_add, Nat.cast_one] using hshift

end OMA.P_mo_425004

open OMA.P_mo_425004 in
theorem OMA.solution : type_of% @OMA.S_mo_425004.main := by
  intro k hk
  dsimp only
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmk : (m : ℝ) + 1 = (k : ℝ) := by
    have : m + 1 = k := by omega
    exact_mod_cast this
  have htail_eq : (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹) =
      (∑' j : ℕ, (((j : ℝ) + 1) ^ 3)⁻¹) - H m := by
    have hsplit := summable_inv_cube.sum_add_tsum_nat_add m
    have hshift : (∑' j : ℕ, ((((j + m : ℕ) : ℝ) + 1) ^ 3)⁻¹) =
        ∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ := by
      refine tsum_congr fun j => ?_
      congr 2
      push_cast
      linarith [hmk]
    rw [hshift] at hsplit
    unfold H
    linarith
  have htail_pos : 0 < ∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ := by
    have hsum : Summable fun j : ℕ => (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ := by
      have := (summable_nat_add_iff m).2 summable_inv_cube
      refine this.congr fun j => ?_
      congr 2; push_cast; linarith [hmk]
    have hle : (((k : ℝ) + (0 : ℕ)) ^ 3)⁻¹ ≤ ∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ :=
      hsum.le_tsum 0 (fun j _ => by positivity)
    have h0 : (0 : ℝ) < (((k : ℝ) + (0 : ℕ)) ^ 3)⁻¹ := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    linarith
  have hconv : Tendsto (fun n : ℕ => (parts (aPoly ((m : ℝ) + 1)) n).1 /
      (parts (aPoly ((m : ℝ) + 1)) n).2) atTop
      (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)⁻¹) := by
    have hU_lim : Tendsto (fun n : ℕ => U m n / (B m m * B m n)) atTop (𝓝 1) := by
      have hsum_lim : Tendsto (fun n : ℕ =>
          ∑ j ∈ range m, (B j m / B m m) * (B j n / B m n)) atTop (𝓝 0) := by
        have := tendsto_finsetSum (range m) fun j hj =>
          (tendsto_B_div j m (mem_range.1 hj)).const_mul (B j m / B m m)
        simpa using this
      have h1 := hsum_lim.add_const (1 : ℝ)
      simp only [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hBmm : B m m ≠ 0 := (B_pos_of_le le_rfl).ne'
      have hBmn : B m n ≠ 0 := (B_pos_of_le hn).ne'
      unfold U
      rw [sum_range_succ, add_div, div_self (mul_ne_zero hBmm hBmn), sum_div]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
    have hW_lim : Tendsto (fun n : ℕ => W m n / (B m m * B m n)) atTop (𝓝 (H m)) := by
      have hsum_lim : Tendsto (fun n : ℕ =>
          ∑ j ∈ range m, (H j * B j m / B m m) * (B j n / B m n)) atTop (𝓝 0) := by
        have := tendsto_finsetSum (range m) fun j hj =>
          (tendsto_B_div j m (mem_range.1 hj)).const_mul (H j * B j m / B m m)
        simpa using this
      have h1 := hsum_lim.add_const (H m)
      simp only [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hBmm : B m m ≠ 0 := (B_pos_of_le le_rfl).ne'
      have hBmn : B m n ≠ 0 := (B_pos_of_le hn).ne'
      unfold W
      rw [sum_range_succ, add_div, show H m * B m m * B m n / (B m m * B m n) = H m by field_simp,
        sum_div]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
    have hWU_lim : Tendsto (fun n : ℕ => W m n / U m n) atTop (𝓝 (H m)) := by
      have hdiv := hW_lim.div hU_lim one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hBmm : 0 < B m m := B_pos_of_le le_rfl
      have hBmn : 0 < B m n := B_pos_of_le hn
      have hprod : B m m * B m n ≠ 0 := (mul_pos hBmm hBmn).ne'
      have hUpos : 0 < U m n := by
        unfold U
        rw [sum_range_succ]
        have hnn : 0 ≤ ∑ j ∈ range m, B j m * B j n :=
          sum_nonneg fun j _ => mul_nonneg (B_nonneg j m) (B_nonneg j n)
        linarith [mul_pos hBmm hBmn]
      simp only [Pi.div_apply]
      field_simp
    have hH_lim : Tendsto H atTop (𝓝 (∑' j : ℕ, (((j : ℝ) + 1) ^ 3)⁻¹)) :=
      summable_inv_cube.hasSum.tendsto_sum_nat
    have hVU_lim : Tendsto (fun n : ℕ => V m n / U m n) atTop
        (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)) := by
      rw [htail_eq]
      have hsub := hH_lim.sub hWU_lim
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hBmm : 0 < B m m := B_pos_of_le le_rfl
      have hBmn : 0 < B m n := B_pos_of_le hn
      have hUpos : 0 < U m n := by
        unfold U
        rw [sum_range_succ]
        have hnn : 0 ≤ ∑ j ∈ range m, B j m * B j n :=
          sum_nonneg fun j _ => mul_nonneg (B_nonneg j m) (B_nonneg j n)
        linarith [mul_pos hBmm hBmn]
      unfold V
      field_simp [hUpos.ne']
    have hinv := hVU_lim.inv₀ htail_pos.ne'
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [parts_eq m n]
    dsimp only
    have hfac : (n.factorial : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
    rw [inv_div, mul_div_mul_left _ _ hfac]
  have ha_eq₁ : (fun x : ℝ => x ^ 3 + (x - 1) ^ 3 + 2 * (k : ℝ) * ((k : ℝ) - 1) * (2 * x - 1)) =
      aPoly ((m : ℝ) + 1) := by
    ext x; unfold aPoly; rw [hmk]; ring
  have ha_eq₂ : (fun x : ℝ => (2 * x - 1) * (x * (x - 1) + (k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2)) =
      aPoly ((m : ℝ) + 1) := by
    ext x; unfold aPoly; rw [hmk]
  refine ⟨by rw [htail_eq]; rfl, ?_, ?_⟩
  · rw [ha_eq₁]; exact hconv
  · rw [ha_eq₂]; exact hconv
