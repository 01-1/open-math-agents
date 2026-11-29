import OMAStatements.S_oeis_a192759
import Mathlib

namespace A192759
open Polynomial OMA.S_oeis_a192759

def u : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((u n).2 + ((n + 1 + 5) / 5 : ℕ), (u n).1 + (u n).2)

lemma a_eq (n : ℕ) : a n = (u n).2 := by
  obtain ⟨q, h⟩ : ∃ q, p n = C (u n).2 * X + C (u n).1 + (X ^ 2 - X - 1) * q := by
    induction n with
    | zero => exact ⟨0, by simp [p, u]⟩
    | succ n ih => obtain ⟨q, h⟩ := ih; exact ⟨X * q + C (u n).2, by rw [p, h, u]; simp only [map_add]; ring⟩
  rw [a, (div_modByMonic_unique q _ (by monicity!) ⟨h.symm, degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
  rw [coeff_add, coeff_C_mul_X, coeff_C]; simp

lemma inv (n : ℕ) : (u n).1 = A124502 (n + 1) ∧ (u n).2 = ∑ k ∈ Finset.Icc 1 n, A124502 k ∧
    A124502 (n + 2) = ∑ k ∈ Finset.Icc 1 n, A124502 k + ((n + 6) / 5 : ℕ) := by
  induction n with
  | zero => simp [u, A124502]
  | succ n ih =>
    simp only [u, A124502, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    split_ifs <;> simp <;> omega

end A192759

open PowerSeries A192759 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192759.main := by
  rw [show OMA.S_oeis_a192759.a = fun n => (u n).2 from funext a_eq]
  refine ⟨?_, fun n => (inv n).2.1⟩
  ext n
  rw [show mk (fun n => (u n).2) * ((X ^ 2 + X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X - 1) ^ 2) = -mk (fun n => (u n).2) + 2 • (mk (fun n => (u n).2) * X) - mk (fun n => (u n).2) * X ^ 3 + mk (fun n => (u n).2) * X ^ 5 - 2 • (mk (fun n => (u n).2) * X ^ 6) + mk (fun n => (u n).2) * X ^ 8 by simp; ring]
  simp only [map_add, map_sub, map_neg, map_nsmul, coeff_mul_X_pow', coeff_mk]
  rcases n with _|_|_|_|_|_|_|_|n <;> simp [u, coeff_X] <;> omega
