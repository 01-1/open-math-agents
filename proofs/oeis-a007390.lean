import OMAStatements.S_oeis_a007390
import Mathlib

namespace OMA.S_oeis_a007390

lemma lucas_rec (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := by
  unfold lucas
  have a1 : ((Nat.fib (k + 3) : ℕ) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    exact_mod_cast (Nat.fib_add_two (n := k + 1))
  have a2 : ((Nat.fib (k + 2) : ℕ) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast (Nat.fib_add_two (n := k))
  show 2 * (Nat.fib (k + 3) : ℤ) - Nat.fib (k + 2) = (2 * (Nat.fib (k + 2) : ℤ) - Nat.fib (k + 1)) + (2 * (Nat.fib (k + 1) : ℤ) - Nat.fib k)
  linear_combination 2 * a1 - a2

lemma b_rec (k : ℕ) (hk : 2 ≤ k) : b (k + 4) = 2 * b (k + 2) - b k := by
  unfold b
  split_ifs <;> push_cast <;> first | omega | simp_all

lemma a_rec (m : ℕ) : a (m + 8) = a (m + 7) + 3 * a (m + 6) - 2 * a (m + 5) - 3 * a (m + 4)
      + a (m + 3) + a (m + 2) := by
  unfold a
  have h4 : lucas (m + 8) = lucas (m + 7) + lucas (m + 6) := lucas_rec (m + 6)
  have h2 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := lucas_rec (m + 4)
  have h0 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := lucas_rec (m + 2)
  have g2 : b (m + 6) = 2 * b (m + 4) - b (m + 2) := b_rec (m + 2) (by omega)
  have g3 : b (m + 7) = 2 * b (m + 5) - b (m + 3) := b_rec (m + 3) (by omega)
  have g4 : b (m + 8) = 2 * b (m + 6) - b (m + 4) := b_rec (m + 4) (by omega)
  linear_combination h4 - 2 * h2 + h0 - g4 + g3 + g2

lemma a_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 4 ∧ a 5 = 5 ∧ a 6 = 15 ∧ a 7 = 21 := by
  simp [a, lucas, b, Nat.fib_add_two]

end OMA.S_oeis_a007390

open OMA.S_oeis_a007390 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007390.main := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := a_small
  refine ⟨?_, ?_⟩
  · have e : (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
        PowerSeries.mk a = PowerSeries.mk a - PowerSeries.X ^ 1 * PowerSeries.mk a
        - 3 • (PowerSeries.X ^ 2 * PowerSeries.mk a) + 2 • (PowerSeries.X ^ 3 * PowerSeries.mk a)
        + 3 • (PowerSeries.X ^ 4 * PowerSeries.mk a) - PowerSeries.X ^ 5 * PowerSeries.mk a
        - PowerSeries.X ^ 6 * PowerSeries.mk a := by
      simp only [nsmul_eq_mul]; ring
    have r : (PowerSeries.X ^ 4 * (4 + PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) : PowerSeries ℤ)
        = 4 • PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - 2 • PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
      simp only [nsmul_eq_mul]; ring
    rw [e, r]
    ext n
    simp only [map_sub, map_add, map_nsmul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
      PowerSeries.coeff_mk]
    by_cases hn : 8 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have := a_rec m
      simp only [show ¬ (m + 8 = 4) by omega, show ¬ (m + 8 = 5) by omega,
        show ¬ (m + 8 = 6) by omega, show ¬ (m + 8 = 7) by omega, if_false,
        show 1 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega,
        show 4 ≤ m + 8 by omega, show 5 ≤ m + 8 by omega, show 6 ≤ m + 8 by omega, if_true,
        show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
        show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
        show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      linarith
    · interval_cases n <;> simp [s0, s1, s2, s3, s4, s5, s6, s7]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have := a_rec m
    simpa [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
        show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
        show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega] using this
