import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2

/-!
# Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H1

If `p ^ L ∣ n + 1` then for every `1 ≤ j ≤ L` we have `p ^ j ∣ n + 1`, so `n % p ^ j = p ^ j - 1` and
`p ^ j ≤ 2 (p ^ j - 1)`; moreover `p ^ j ≤ n + 1 ≤ 2 n`, so `j ≤ log_p (2n)`. Hence `Icc 1 L` lies in
the filtered set, whose card is therefore at least `L`.
-/

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hp2 := hp.two_le
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hpj2 : 2 ≤ p ^ j := le_trans hp2 (Nat.le_self_pow (by omega) p)
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hjdvd
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hm : n + 1 ≡ (p ^ j - 1) + 1 [MOD p ^ j] := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p ^ j)]
        exact (Nat.modEq_zero_iff_dvd.mpr hjdvd).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      have h' := Nat.ModEq.add_right_cancel' 1 hm
      have h'' : n % p ^ j = (p ^ j - 1) % p ^ j := h'
      rw [h'', Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, Nat.le_log_of_pow_le (by omega) (by omega)⟩, ?_⟩
    rw [hmod]
    omega
  have h := Finset.card_le_card hsub
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
