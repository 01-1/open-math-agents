import OMAStatements.S_oeis_a238208
import Mathlib

open OMA.S_oeis_a238208

noncomputable def pp (r N : ℕ) : ℤ := PowerSeries.coeff N (factors r)

theorem pp_zero (N : ℕ) : pp 0 N = if N = 0 then 1 else 0 := by
  simp [pp, factors, PowerSeries.coeff_one]

theorem pp_succ (r N : ℕ) : pp (r + 1) N =
    ∑ j ∈ Finset.range (N + 1), if (r + 1) * j ≤ N then pp r (N - (r + 1) * j) else 0 := by
  unfold pp
  rw [factors, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (geometric (r + 1)) * PowerSeries.coeff b (factors r))]
  simp only [geometric, PowerSeries.coeff_mk, ite_mul, one_mul, zero_mul, Nat.succ_eq_add_one]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have himg : (Finset.range (N + 1)).filter (fun a => r + 1 ∣ a) =
      ((Finset.range (N + 1)).filter (fun j => (r + 1) * j ≤ N)).image (fun j => (r + 1) * j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, by omega⟩, rfl⟩
      nlinarith
    · rintro ⟨j, ⟨_, hj⟩, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  rw [himg, Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

theorem ext_range (f : ℕ → ℤ) (N M : ℕ) (h : N ≤ M) (hz : ∀ j, N ≤ j → f j = 0) :
    ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range M, f j := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  exact hz j (by omega)

theorem tails_eq (r : ℕ) : ∀ l t : ℕ, tails r l t =
    if r * l + r * (r - 1) / 2 ≤ t then pp r (t - (r * l + r * (r - 1) / 2)) else 0 := by
  induction r with
  | zero =>
    intro l t
    simp only [tails, zero_mul, Nat.zero_sub, Nat.zero_div, add_zero, zero_le, if_true,
      Nat.sub_zero, pp_zero]
  | succ r ih =>
    intro l t
    have hK : (r + 1) * (r + 1 - 1) / 2 = r * (r - 1) / 2 + r := by
      rcases r with _ | r
      · simp
      · have h1 : 2 ∣ (r + 1) * r := by
          rw [mul_comm]; exact (Nat.even_mul_succ_self r).two_dvd
        have h2 : 2 ∣ (r + 1 + 1) * (r + 1) := by
          rw [mul_comm]; exact (Nat.even_mul_succ_self (r + 1)).two_dvd
        rw [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega]
        have e : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        omega
    rw [hK]
    simp only [tails]
    rw [Finset.sum_congr rfl (fun j _ => by rw [ih])]
    generalize r * (r - 1) / 2 = H
    have hterm : ∀ j ∈ Finset.range (t + 1),
        (if l + j ≤ t then (if r * (l + j + 1) + H ≤ t - (l + j) then
          pp r (t - (l + j) - (r * (l + j + 1) + H)) else 0) else 0) =
        (if (r + 1) * l + (H + r) + (r + 1) * j ≤ t then
          pp r (t - ((r + 1) * l + (H + r)) - (r + 1) * j) else 0) := by
      intro j _
      have e1 : r * (l + j + 1) = r * l + r * j + r := by ring
      have e2 : (r + 1) * l = r * l + l := by ring
      have e3 : (r + 1) * j = r * j + j := by ring
      rw [e1, e2, e3]
      by_cases hc : r * l + l + (H + r) + (r * j + j) ≤ t
      · rw [if_pos (by omega), if_pos (by omega), if_pos hc]
        congr 1
        omega
      · rw [if_neg hc]
        split_ifs with h1 h2
        · exfalso; omega
        · rfl
        · rfl
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hle
    · rw [pp_succ, ext_range _ (t - ((r + 1) * l + (H + r)) + 1) (t + 1) (by omega)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : (r + 1) * l + (H + r) + (r + 1) * j ≤ t
        · rw [if_pos hc, if_pos (by omega)]
        · rw [if_neg hc, if_neg (by omega)]
      · intro j hj
        rw [if_neg]
        intro h
        have : j ≤ (r + 1) * j := Nat.le_mul_of_pos_left j (by omega)
        omega
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro h; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a238208.main := by
  intro n
  unfold a
  by_cases hn : n = 0
  · subst hn
    simp [PowerSeries.coeff_mul_X_pow']
  · rw [if_neg hn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tails_eq, PowerSeries.coeff_mul_X_pow']
    have e : (k + 1) * (2 * k + 1) = 2 * k * 2 + 2 * k * (2 * k - 1) / 2 + 1 := by
      rcases k with _ | k
      · simp
      · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
          show 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
        ring
    rw [e]
    by_cases hc : 2 * k * 2 + 2 * k * (2 * k - 1) / 2 ≤ n - 1
    · rw [if_pos hc, if_pos (by omega)]
      unfold pp
      rw [show n - 1 - (2 * k * 2 + 2 * k * (2 * k - 1) / 2) =
        n - (2 * k * 2 + 2 * k * (2 * k - 1) / 2 + 1) by omega]
    · rw [if_neg hc, if_neg (by omega)]
