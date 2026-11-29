import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3.H1 := by
  classical
  intro k n p m hp hkn hkp hbound
  have : Fact p.Prime := ⟨hp⟩
  by_cases hhit : ∃ i₀ ∈ Finset.range (k + 1), padicValNat p (n - i₀) ≠ 0
  · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hhit
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hdiv_i₀ : p ∣ n - i₀ :=
      (pow_one p) ▸ ((Nat.pow_dvd_pow p (Nat.pos_of_ne_zero hi₀_ne)).trans pow_padicValNat_dvd)
    have hzero : ∀ i ∈ (Finset.range (k + 1)).erase i₀, padicValNat p (n - i) = 0 := by
      intro i hi
      obtain ⟨hne, hi_mem⟩ := Finset.mem_erase.mp hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      by_contra h_nz
      have hdiv_i : p ∣ n - i :=
        (pow_one p) ▸ ((Nat.pow_dvd_pow p (Nat.pos_of_ne_zero h_nz)).trans pow_padicValNat_dvd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (n - i) - (n - i₀) = i₀ - i := by omega
        have hd : p ∣ i₀ - i := hsub ▸ Nat.dvd_sub hdiv_i hdiv_i₀
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have hsub : (n - i₀) - (n - i) = i - i₀ := by omega
        have hd : p ∣ i - i₀ := hsub ▸ Nat.dvd_sub hdiv_i₀ hdiv_i
        have hle := Nat.le_of_dvd (by omega) hd
        omega
    rw [← Finset.add_sum_erase _ _ hi₀_mem, Finset.sum_eq_zero hzero, add_zero]
    exact hbound i₀ hi₀_le
  · push Not at hhit
    rw [Finset.sum_eq_zero hhit]
    exact Nat.zero_le m
