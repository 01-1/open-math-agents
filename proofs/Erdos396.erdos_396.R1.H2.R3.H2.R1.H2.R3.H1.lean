import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3
import Mathlib

namespace OMA.Fable

theorem val_sum_le (k n p m : ℕ) (hkp : k + 1 < p)
    (h : ∀ i ≤ k, padicValNat p (n - i) ≤ m) (hkn : k < n) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m := by
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hd⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · exact h i₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀))
    · intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      rw [Finset.mem_range] at hi₀ hj
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p ∣ (n - j) - (n - i₀) := Nat.dvd_sub hdj hd
        rw [show (n - j) - (n - i₀) = i₀ - j by omega] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 : p ∣ (n - i₀) - (n - j) := Nat.dvd_sub hd hdj
        rw [show (n - i₀) - (n - j) = j - i₀ by omega] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
    · intro hni
      exact absurd hi₀ hni
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      exact padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨i, hi, hd⟩)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro k n p m _ hkn hkp h
  exact OMA.Fable.val_sum_le k n p m hkp h hkn
