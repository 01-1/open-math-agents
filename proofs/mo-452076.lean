import OMAStatements.S_mo_452076

namespace OMA.X_mo_452076

open ArithmeticFunction OMA.S_mo_452076

private theorem reindex (n d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.Icc 1 (n / d), (moebius d : ℚ) * (1 / (i : ℚ))) =
    ∑ k ∈ (Finset.Icc 1 n).filter (d ∣ ·), (d : ℚ) * (moebius d : ℚ) / k := by
  refine Finset.sum_bij (fun i _ => d * i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hin⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d i⟩
    · exact Nat.mul_pos hd hi
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hin
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd hij
  · intro k hk
    obtain ⟨hk, ⟨i, rfl⟩⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk, hkn⟩ := Finset.mem_Icc.mp hk
    refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h
      have : i = 0 := by omega
      simp [this] at hk
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hkn)
  · intro i hi
    have hi' : 0 < i := (Finset.mem_Icc.mp hi).1
    push_cast
    field_simp [Nat.ne_of_gt hd, Nat.ne_of_gt hi']

theorem result (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (moebius d : ℚ) * H (n / d) =
      ∑ k ∈ Finset.Icc 1 n, (a (Nat.gcd n k) : ℚ) / k := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, ∑ k ∈ (Finset.Icc 1 n).filter (d ∣ ·),
        (d : ℚ) * (moebius d : ℚ) / k := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [H, Finset.mul_sum]
      exact reindex n d (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors.filter (· ∣ k),
        (d : ℚ) * (moebius d : ℚ) / k := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hDiv : n.divisors.filter (· ∣ k) = (n.gcd k).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hn' : n ≠ 0 := Nat.ne_of_gt hn
        have hg : n.gcd k ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hn)
        simp [hn', hg]
      rw [hDiv, a, Int.cast_sum, Finset.sum_div]
      push_cast
      rfl

end OMA.X_mo_452076

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  exact OMA.X_mo_452076.result
