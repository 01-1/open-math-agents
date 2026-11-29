import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2

/-!
# Step Erdos396.erdos_396.R3.H2.R2.H1

Since `p > k + 1`, at most one of the `k + 1` consecutive numbers `n - k, …, n` is divisible by `p`
(two multiples of `p` differ by at least `p > k`). The terms with `p ∤ n - i` vanish, so the sum has at
most one nonzero term, which is `≤ m` by hypothesis.
-/

-- Step Erdos396.erdos_396.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2.H1 := by
  intro k n p m hp hkn hkp hv
  have hfilt : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i => p ∣ n - i), padicValNat p (n - i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · exact padicValNat.eq_zero_of_not_dvd h
  have hcard : ((Finset.range (k + 1)).filter (fun i => p ∣ n - i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_range] at ha1 hb1
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have hd : p ∣ (n - a) - (n - b) := Nat.dvd_sub ha2 hb2
      have he : (n - a) - (n - b) = b - a := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : p ∣ (n - b) - (n - a) := Nat.dvd_sub hb2 ha2
      have he : (n - b) - (n - a) = a - b := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  rw [hfilt]
  calc ∑ i ∈ (Finset.range (k + 1)).filter (fun i => p ∣ n - i), padicValNat p (n - i)
      ≤ ∑ _i ∈ (Finset.range (k + 1)).filter (fun i => p ∣ n - i), m :=
        Finset.sum_le_sum (fun i hi => hv i (by
          have := (Finset.mem_filter.mp hi).1
          rw [Finset.mem_range] at this
          omega))
    _ = ((Finset.range (k + 1)).filter (fun i => p ∣ n - i)).card * m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * m := Nat.mul_le_mul_right _ hcard
    _ = m := one_mul m
