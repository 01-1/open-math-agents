import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3.H1 := by
  intro k n p m hp hkn hkp hle
  by_cases hex : ∃ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≠ 0
  · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hp_dvd₀ : p ∣ n - i₀ := by
      by_contra hnd
      exact hi₀_ne (padicValNat.eq_zero_of_not_dvd hnd)
    have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i₀ → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hp_dvdj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (n - j) - (n - i₀) = i₀ - j := by omega
        have hd : p ∣ i₀ - j := by
          rw [← hdiff]
          exact Nat.dvd_sub hp_dvdj hp_dvd₀
        have hpos : 0 < i₀ - j := by omega
        have := Nat.le_of_dvd hpos hd
        omega
      · have hdiff : (n - i₀) - (n - j) = j - i₀ := by omega
        have hd : p ∣ j - i₀ := by
          rw [← hdiff]
          exact Nat.dvd_sub hp_dvd₀ hp_dvdj
        have hpos : 0 < j - i₀ := by omega
        have := Nat.le_of_dvd hpos hd
        omega
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀_mem h)]
    exact hle i₀ hi₀_le
  · push_neg at hex
    have hsum0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero hex
    omega
