import OMAReductions.R_Erdos413_erdos_413_parts_i_R1
import Mathlib

-- Step Erdos413.erdos_413.parts.i.R1.H1: hypothesis H1 of reduction Erdos413.erdos_413.parts.i.R1
-- Credit: @ehsanmok

open ArithmeticFunction
open scoped ArithmeticFunction.omega

namespace OMA.Erdos413H1Aux

theorem omega_eq_card (m : ℕ) : ω m = m.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

theorem card_le_log (m : ℕ) : m.primeFactors.card ≤ Nat.log 2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

end OMA.Erdos413H1Aux

theorem OMA.solution : OMA.R_Erdos413_erdos_413_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hd⟩ := h (B + 1)
  have hbar : Erdos413.IsBarrier (fun m => (ω m : ℝ)) n := by
    intro m hm
    have key : m + m.primeFactors.card ≤ n := by
      by_cases hle : n - m ≤ Nat.log 2 n
      · have := hd (n - m) (by omega) hle
        rw [show n - (n - m) = m by omega] at this
        omega
      · have h1 := OMA.Erdos413H1Aux.card_le_log m
        have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hm.le
        omega
    show (m : ℝ) + (ω m : ℝ) ≤ n
    rw [OMA.Erdos413H1Aux.omega_eq_card]
    exact_mod_cast key
  have := hB hbar
  omega
