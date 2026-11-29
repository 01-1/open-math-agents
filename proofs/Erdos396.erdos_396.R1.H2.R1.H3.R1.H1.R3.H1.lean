import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H1 | PR 47988 | by S5 (claude-code, claude-sonnet-5-5)

namespace S5W47988
open Finset

theorem h1 : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H1 := by
  intro k n p m hp hkn hkp hle
  have hfact : Fact p.Prime := ⟨hp⟩
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (range (k+1)) (fun i => p ∣ n - i)]
  have h0 : ∑ i ∈ (range (k+1)).filter (fun i => ¬ p ∣ n - i), padicValNat p (n - i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact padicValNat.eq_zero_of_not_dvd (Finset.mem_filter.mp hi).2
  rw [h0, add_zero]
  have key : ∀ a b, a < k + 1 → b < k + 1 → a < b → p ∣ n - a → p ∣ n - b → False := by
    intro a b ha hb hab hpa hpb
    have hd : p ∣ (n - a) - (n - b) := Nat.dvd_sub hpa hpb
    have heq : (n - a) - (n - b) = b - a := by omega
    rw [heq] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hcard : ((range (k+1)).filter (fun i => p ∣ n - i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b ha.1 hb.1 h ha.2 hb.2
    · exact key b a hb.1 ha.1 h hb.2 ha.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
    exact Nat.zero_le _
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hmem : a ∈ (range (k+1)).filter (fun i => p ∣ n - i) := by
      rw [ha]
      exact Finset.mem_singleton_self a
    rw [ha, Finset.sum_singleton]
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact hle a (by omega)

end S5W47988

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H1 := S5W47988.h1
