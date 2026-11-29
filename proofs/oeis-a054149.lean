import OMAStatements.S_oeis_a054149
import Mathlib

namespace OMA.S_oeis_a054149

def e : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | (k+3) => 4 * e (k+2) - 2 * e (k+1)

def F (k : ℕ) : ℚ := ∑ j ∈ Finset.range (k+1), ((k:ℚ) + 2 - j) * e j
def Q (k : ℕ) : ℚ := ∑ j ∈ Finset.range (k+1), e j

lemma F_succ (k : ℕ) : F (k+1) = F k + Q k + 2 * e (k+1) := by
  unfold F Q
  rw [Finset.sum_range_succ _ (k+1)]
  have : ∑ j ∈ Finset.range (k+1), (((k+1:ℕ):ℚ) + 2 - j) * e j
      = ∑ j ∈ Finset.range (k+1), (((k:ℚ) + 2 - j) * e j + e j) := by
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [this, Finset.sum_add_distrib]
  push_cast
  ring

lemma FQ (k : ℕ) : F (k+1) = e (k+2) ∧ Q (k+1) = e (k+2) - 2 * e (k+1) := by
  induction k with
  | zero =>
    constructor
    · simp [F, e, Finset.sum_range_succ]
      norm_num
    · simp [Q, e, Finset.sum_range_succ]
      norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [F_succ, h1, h2]
      show _ = 4 * e (k+2) - 2 * e (k+1)
      ring
    · have : Q (k+1+1) = Q (k+1) + e (k+2) := by
        unfold Q; rw [Finset.sum_range_succ _ (k+1+1)]
      rw [this, h2]
      show _ = 4 * e (k+2) - 2 * e (k+1) - 2 * e (k+2)
      ring

lemma e_succ_F (k : ℕ) : e (k+1) = F k := by
  cases k with
  | zero => simp [F, e]
  | succ k => rw [(FQ k).1]

lemma arith (c : ℕ) (A : ℚ) : ∑ t ∈ Finset.range c, (A + 2 * (t:ℚ)) = c * A + c * (c - 1) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma T_zero (n : ℕ) : T n 0 = n := by simp [T]

lemma T_succ (n k : ℕ) : T n (k+1) = if k+1 ≤ n then
      ∑ j : Fin (k+1), ∑ i ∈ Finset.Icc (n-(k+1)+j.val) n, T i j.val else 0 := by
  rw [T]

lemma inner (m k j : ℕ) (hj : j ≤ k) :
    ∑ i ∈ Finset.Icc (m + j) (k+1+m), (2 * (i:ℚ) - j) = ((k:ℚ) + 2 - j) * (2 * (m:ℚ) + k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hc : (k+1+m) + 1 - (m+j) = k + 2 - j := by omega
  rw [hc]
  have : ∑ t ∈ Finset.range (k+2-j), (2 * ((m + j + t : ℕ):ℚ) - j)
      = ∑ t ∈ Finset.range (k+2-j), ((2 * (m:ℚ) + j) + 2 * (t:ℚ)) := by
    apply Finset.sum_congr rfl; intro t _; push_cast; ring
  rw [this, arith]
  have hc2 : ((k + 2 - j : ℕ) : ℚ) = (k:ℚ) + 2 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc2]; ring

lemma closed (k : ℕ) : ∀ n : ℕ, k ≤ n → 2 * T n k = e k * (2 * (n:ℚ) - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hn
  cases k with
  | zero => simp [T_zero, e]
  | succ k =>
    rw [T_succ, if_pos hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k+1), by omega⟩
    have h1 : k + 1 + m - (k+1) = m := by omega
    rw [h1, Finset.mul_sum]
    have key : ∀ j : Fin (k+1), 2 * ∑ i ∈ Finset.Icc (m + j.val) (k+1+m), T i j.val
        = e j.val * (((k:ℚ) + 2 - j.val) * (2 * (m:ℚ) + k + 1)) := by
      intro j
      have hj : j.val ≤ k := by have := j.2; omega
      rw [← inner m k j.val hj, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact ih j.val (by omega) i (by omega)
    rw [Finset.sum_congr rfl (fun j _ => key j)]
    rw [Fin.sum_univ_eq_sum_range (fun j => e j * (((k:ℚ) + 2 - j) * (2 * (m:ℚ) + k + 1))) (k+1)]
    have : ∑ j ∈ Finset.range (k+1), e j * (((k:ℚ) + 2 - j) * (2 * (m:ℚ) + k + 1))
        = F k * (2 * (m:ℚ) + k + 1) := by
      unfold F; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this, ← e_succ_F]
    push_cast; ring

lemma a_succ (m : ℕ) : 2 * a (m+1) = e (m+1) * (3 * (m:ℚ) + 1) := by
  unfold a
  have h : 2 * (m+1) - 1 = (m+1) + m := by omega
  rw [h]
  have := closed (m+1) ((m+1)+m) (by omega)
  rw [this]
  push_cast
  ring

lemma a_zero : a 0 = 0 := by
  simp [a, T_zero]

lemma a_vals : a 1 = 1 ∧ a 2 = 14 ∧ a 3 = 84 ∧ a 4 = 410 := by
  have h0 := a_succ 0
  have h1 := a_succ 1
  have h2 := a_succ 2
  have h3 := a_succ 3
  simp [e] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

lemma a_rec (m : ℕ) : a (m+5) = 8 * a (m+4) - 20 * a (m+3) + 16 * a (m+2) - 4 * a (m+1) := by
  have h5 : 2 * a (m+5) = e (m+5) * (3 * ((m+4:ℕ):ℚ) + 1) := a_succ (m+4)
  have h4 : 2 * a (m+4) = e (m+4) * (3 * ((m+3:ℕ):ℚ) + 1) := a_succ (m+3)
  have h3 : 2 * a (m+3) = e (m+3) * (3 * ((m+2:ℕ):ℚ) + 1) := a_succ (m+2)
  have h2 : 2 * a (m+2) = e (m+2) * (3 * ((m+1:ℕ):ℚ) + 1) := a_succ (m+1)
  have h1 : 2 * a (m+1) = e (m+1) * (3 * (m:ℚ) + 1) := a_succ m
  have e3 : e (m+3) = 4 * e (m+2) - 2 * e (m+1) := rfl
  have e4 : e (m+4) = 4 * e (m+3) - 2 * e (m+2) := rfl
  have e5 : e (m+5) = 4 * e (m+4) - 2 * e (m+3) := rfl
  rw [e5, e4, e3] at h5
  rw [e4, e3] at h4
  rw [e3] at h3
  push_cast at h5 h4 h3 h2
  linear_combination (1/2) * (h5 - 8 * h4 + 20 * h3 - 16 * h2 + 4 * h1)

open PowerSeries in
lemma gf : (2*X^2-4*X+1)^2 * mk a = (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) := by
  have key : (2*X^2-4*X+1)^2 * mk a = mk a - C (8:ℚ) * (X^1 * mk a) + C (20:ℚ) * (X^2 * mk a)
      - C (16:ℚ) * (X^3 * mk a) + C (4:ℚ) * (X^4 * mk a) := by
    simp only [map_ofNat]; ring
  have rhs : (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) =
      C (2:ℚ) * X^4 - C (8:ℚ) * X^3 + C (6:ℚ) * X^2 + C (1:ℚ) * X^1 := by
    simp only [map_ofNat, map_one]; ring
  rw [key, rhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_X]
  obtain ⟨v1, v2, v3, v4⟩ := a_vals
  rcases n with _ | _ | _ | _ | _ | n
  · simp [a_zero]
  · simp [a_zero, v1]
  · simp [a_zero, v1, v2]; norm_num
  · simp [a_zero, v1, v2, v3]; norm_num
  · simp [a_zero, v1, v2, v3, v4]; norm_num
  · have := a_rec n
    simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
      show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega]
    have e5 : a (n+1+1+1+1+1) = a (n+5) := rfl
    simp
    linarith

end OMA.S_oeis_a054149

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a054149.main := by
  refine ⟨OMA.S_oeis_a054149.gf, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have := OMA.S_oeis_a054149.a_rec m
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
  exact this
