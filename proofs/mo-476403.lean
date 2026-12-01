import OMAStatements.S_mo_476403

open OMA.S_mo_476403 Filter Asymptotics Real MeasureTheory Finset
open scoped Topology

namespace MO476403Proof

private def N (k : ℕ) : ℕ := 2 ^ (4 * k + 8)
private def H (k : ℕ) : ℕ := 2 ^ (3 * k + 6)

private lemma H_pos (k : ℕ) : 0 < H k := by unfold H; positivity
private lemma N_pos (k : ℕ) : 0 < N k := by unfold N; positivity

private lemma four_mul_H_le_N (k : ℕ) : 4 * H k ≤ N k := by
  unfold H N
  have h1 : 4 * 2 ^ (3 * k + 6) = 2 ^ (3 * k + 8) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    congr 1; omega
  rw [h1]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma H_lt_N (k : ℕ) : H k < N k := by
  have := four_mul_H_le_N k
  have := H_pos k
  omega

private lemma block_gap (k : ℕ) : N k + H k < N (k + 1) - H (k + 1) := by
  have h1 : N (k + 1) = 16 * N k := by
    unfold N
    rw [show 4 * (k + 1) + 8 = (4 * k + 8) + 4 by omega, pow_add]
    ring
  have h2 : H (k + 1) = 8 * H k := by
    unfold H
    rw [show 3 * (k + 1) + 6 = (3 * k + 6) + 3 by omega, pow_add]
    ring
  have h3 := four_mul_H_le_N k
  have h4 := H_pos k
  omega

private lemma block_lt_of_lt {j k : ℕ} (hjk : j < k) : N j + H j < N k - H k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | rfl
    · have h1 := ih hlt
      have h2 := block_gap k
      have h3 := H_lt_N k
      omega
    · exact block_gap j

private lemma block_unique {j k m : ℕ}
    (hj : N j - H j ≤ m ∧ m ≤ N j + H j)
    (hk : N k - H k ≤ m ∧ m ≤ N k + H k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · have := block_lt_of_lt h; omega
  · exact h
  · have := block_lt_of_lt h; omega

private lemma N0_sub_H0_pos : 0 < N 0 - H 0 := by
  unfold N H; decide

private lemma N_sub_H_pos (k : ℕ) : 0 < N k - H k := by
  have := H_lt_N k; omega

open Classical in
private noncomputable def S2 (m : ℕ) : ℝ :=
  if h : ∃ k : ℕ, N k - H k ≤ m ∧ m ≤ N k + H k then
    let k := h.choose
    if m ≤ N k then ((m - (N k - H k) : ℕ) : ℝ) else ((N k + H k - m : ℕ) : ℝ)
  else 0

private lemma S2_zero : S2 0 = 0 := by
  unfold S2
  rw [dif_neg]
  rintro ⟨k, hk1, -⟩
  have := N_sub_H_pos k
  omega

private lemma S2_eq_up {k m : ℕ} (h1 : N k - H k ≤ m) (h2 : m ≤ N k) :
    S2 m = ((m - (N k - H k) : ℕ) : ℝ) := by
  unfold S2
  have hex : ∃ j : ℕ, N j - H j ≤ m ∧ m ≤ N j + H j := ⟨k, h1, by omega⟩
  rw [dif_pos hex]
  have hEq : hex.choose = k := block_unique hex.choose_spec ⟨h1, by omega⟩
  rw [hEq, if_pos h2]

private lemma S2_eq_down {k m : ℕ} (h1 : N k ≤ m) (h2 : m ≤ N k + H k) :
    S2 m = ((N k + H k - m : ℕ) : ℝ) := by
  unfold S2
  have hex : ∃ j : ℕ, N j - H j ≤ m ∧ m ≤ N j + H j := ⟨k, by have := H_lt_N k; omega, h2⟩
  rw [dif_pos hex]
  have hEq : hex.choose = k := block_unique hex.choose_spec ⟨by have := H_lt_N k; omega, h2⟩
  rw [hEq]
  by_cases hm : m ≤ N k
  · rw [if_pos hm]
    have : m = N k := by omega
    subst this
    have := H_lt_N k
    have : N k - (N k - H k) = H k := by omega
    have h' : N k + H k - N k = H k := by omega
    rw [this, h']
  · rw [if_neg hm]

private lemma S2_eq_zero_of_outside {m : ℕ}
    (h : ∀ k : ℕ, ¬ (N k - H k ≤ m ∧ m ≤ N k + H k)) : S2 m = 0 := by
  unfold S2
  rw [dif_neg]
  rintro ⟨k, hk⟩
  exact h k hk

private lemma S2_at_N (k : ℕ) : S2 (N k) = (H k : ℝ) := by
  rw [S2_eq_down le_rfl (Nat.le_add_right _ _)]
  have : N k + H k - N k = H k := by omega
  rw [this]

private lemma S2_nonneg (m : ℕ) : 0 ≤ S2 m := by
  unfold S2
  split_ifs <;> positivity

private lemma H_eq_N_rpow (k : ℕ) : (H k : ℝ) = (N k : ℝ) ^ (3 / 4 : ℝ) := by
  unfold H N
  have h1 : ((2 ^ (4 * k + 8) : ℕ) : ℝ) = (2 : ℝ) ^ ((4 * k + 8 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((4 * k + 8 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 * k + 6 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma S2_le_two_rpow (m : ℕ) : S2 m ≤ 2 * (m : ℝ) ^ (3 / 4 : ℝ) := by
  by_cases h : ∃ k : ℕ, N k - H k ≤ m ∧ m ≤ N k + H k
  · obtain ⟨k, hk1, hk2⟩ := h
    by_cases hm : m ≤ N k
    · rw [S2_eq_up hk1 hm]
      have hbound : m - (N k - H k) ≤ H k := by omega
      have h1 : ((m - (N k - H k) : ℕ) : ℝ) ≤ (H k : ℝ) := by exact_mod_cast hbound
      have hNk_le : (N k : ℝ) ≤ 2 * (m : ℝ) := by
        have := four_mul_H_le_N k
        have hnat : N k ≤ 2 * m := by omega
        exact_mod_cast hnat
      have h2 : (N k : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * (m : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hNk_le (by norm_num)
      have h2r : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
      have h3 : (2 : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (m : ℝ) ^ (3 / 4 : ℝ) := by
        gcongr
      rw [H_eq_N_rpow] at h1
      linarith
    · rw [S2_eq_down (by omega) hk2]
      have hbound : N k + H k - m ≤ H k := by omega
      have h1 : ((N k + H k - m : ℕ) : ℝ) ≤ (H k : ℝ) := by exact_mod_cast hbound
      have hNk_le : (N k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show N k ≤ m by omega)
      have h2 : (N k : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hNk_le (by norm_num)
      rw [H_eq_N_rpow] at h1
      have hnonneg : 0 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
      linarith
  · rw [S2_eq_zero_of_outside fun k hk => h ⟨k, hk⟩]
    positivity

private noncomputable def a1 (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-1 / 4 : ℝ)

private noncomputable def a2 (n : ℕ) : ℝ :=
  if n = 0 then 0 else S2 n - S2 (n - 1)

private noncomputable def a (n : ℕ) : ℝ := a1 n + a2 n

private lemma a2_up {k n : ℕ} (h1 : N k - H k < n) (h2 : n ≤ N k) : a2 n = 1 := by
  have hn : n ≠ 0 := by omega
  unfold a2
  rw [if_neg hn, S2_eq_up (k := k) (by omega) h2, S2_eq_up (k := k) (by omega) (by omega)]
  have hsub : n - (N k - H k) = (n - 1 - (N k - H k)) + 1 := by omega
  rw [hsub, Nat.cast_add, Nat.cast_one]
  ring

private lemma a2_down {k n : ℕ} (h1 : N k < n) (h2 : n ≤ N k + H k) : a2 n = -1 := by
  have hn : n ≠ 0 := by omega
  unfold a2
  rw [if_neg hn, S2_eq_down (k := k) (by omega) h2, S2_eq_down (k := k) (by omega) (by omega)]
  have hsub : N k + H k - (n - 1) = (N k + H k - n) + 1 := by omega
  rw [hsub, Nat.cast_add, Nat.cast_one]
  ring

private lemma a2_zero_of_outside {n : ℕ}
    (h : ∀ k : ℕ, ¬ (N k - H k < n ∧ n ≤ N k + H k)) : a2 n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [a2]
  · unfold a2
    rw [if_neg hn]
    have hS_n : S2 n = 0 := by
      by_cases hex : ∃ k : ℕ, N k - H k ≤ n ∧ n ≤ N k + H k
      · obtain ⟨k, hk1, hk2⟩ := hex
        have hEq : n = N k - H k := by
          by_contra hne
          exact h k ⟨by omega, hk2⟩
        rw [hEq, S2_eq_up le_rfl (Nat.sub_le _ _)]
        simp
      · exact S2_eq_zero_of_outside fun k hk => hex ⟨k, hk⟩
    have hS_prev : S2 (n - 1) = 0 := by
      by_cases hex : ∃ k : ℕ, N k - H k ≤ n - 1 ∧ n - 1 ≤ N k + H k
      · obtain ⟨k, hk1, hk2⟩ := hex
        have hEq : n - 1 = N k + H k := by
          by_contra hne
          exact h k ⟨by omega, by omega⟩
        rw [hEq, S2_eq_down (Nat.le_add_right _ _) le_rfl]
        simp
      · exact S2_eq_zero_of_outside fun k hk => hex ⟨k, hk⟩
    rw [hS_n, hS_prev, sub_zero]

private lemma a2_abs_le_one (n : ℕ) : |a2 n| ≤ 1 := by
  by_cases hex : ∃ k : ℕ, N k - H k < n ∧ n ≤ N k + H k
  · obtain ⟨k, hk1, hk2⟩ := hex
    by_cases hle : n ≤ N k
    · rw [a2_up hk1 hle]; norm_num
    · rw [a2_down (by omega) hk2]; norm_num
  · rw [a2_zero_of_outside fun k hk => hex ⟨k, hk⟩]
    norm_num

private lemma a1_abs_le_one (n : ℕ) : |a1 n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [a1]
  · unfold a1
    rw [if_neg hn, abs_of_nonneg (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    calc (n : ℝ) ^ (-1 / 4 : ℝ) ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = 1 := Real.rpow_zero _

private lemma a_abs_le_two (n : ℕ) : |a n| ≤ 2 := by
  unfold a
  linarith [abs_add_le (a1 n) (a2 n), a1_abs_le_one n, a2_abs_le_one n]

private lemma partialSum_a2_eq (x : ℝ) : partialSum a2 x = S2 ⌊x⌋₊ := by
  unfold partialSum
  set M := ⌊x⌋₊
  induction M with
  | zero => simp [S2_zero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    unfold a2
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma rpow_three_fourths_step_upper (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-1 / 4 : ℝ) ≤ (4 / 3 : ℝ) * ((n : ℝ) ^ (3 / 4 : ℝ) - ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
  have hcont : ContinuousOn (fun t : ℝ => t ^ (3 / 4 : ℝ)) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (3 / 4 : ℝ)) ((3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht.1
    have h := Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl ht0.ne')
    norm_num at h
    convert h using 1
    congr 1
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (3 / 4 : ℝ))
    (fun t => (3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ)) hlt hcont hderiv
  have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hsub1, div_one] at hslope
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
  have hpow : (n : ℝ) ^ (-1 / 4 : ℝ) ≤ ξ ^ (-1 / 4 : ℝ) := by
    have h1 : ξ ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hξ_pos.le hξ.2.le (by norm_num)
    have hneg : ∀ y : ℝ, 0 < y → y ^ (-1 / 4 : ℝ) = (y ^ (1 / 4 : ℝ))⁻¹ := fun y _ => by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by linarith)]
    rw [hneg (n : ℝ) hn_pos, hneg ξ hξ_pos]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _) h1
  linarith

private lemma rpow_three_fourths_step_lower (n : ℕ) (hn : 1 ≤ n) :
    (4 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hcont : ContinuousOn (fun t : ℝ => t ^ (3 / 4 : ℝ)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (3 / 4 : ℝ)) ((3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ)) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hn_pos ht.1
    have h := Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl ht0.ne')
    norm_num at h
    convert h using 1
    congr 1
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (3 / 4 : ℝ))
    (fun t => (3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ)) hlt hcont hderiv
  have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hslope
  have hξ_pos : 0 < ξ := lt_trans hn_pos hξ.1
  have hpow : ξ ^ (-1 / 4 : ℝ) ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ξ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le hξ.1.le (by norm_num)
    have hneg : ∀ y : ℝ, 0 < y → y ^ (-1 / 4 : ℝ) = (y ^ (1 / 4 : ℝ))⁻¹ := fun y _ => by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by linarith)]
    rw [hneg (n : ℝ) hn_pos, hneg ξ hξ_pos]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) h1
  linarith

private lemma partialSum_a1_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, a1 n) ≤ (4 / 3 : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := rpow_three_fourths_step_upper (m + 1) (by omega)
    have ha1 : a1 (m + 1) = ((m + 1 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
      unfold a1; simp
    rw [ha1]
    simp only [Nat.add_sub_cancel] at hstep
    linarith

private lemma partialSum_a1_ge (M : ℕ) :
    (4 / 3 : ℝ) * (((M + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - 1) ≤ ∑ n ∈ Finset.Icc 1 M, a1 n := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := rpow_three_fourths_step_lower (m + 1) (by omega)
    have ha1 : a1 (m + 1) = ((m + 1 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
      unfold a1; simp
    rw [ha1]
    linarith

private lemma partialSum_a1_nonneg (M : ℕ) : 0 ≤ ∑ n ∈ Finset.Icc 1 M, a1 n := by
  refine Finset.sum_nonneg fun n _ => ?_
  unfold a1
  split_ifs <;> positivity

private lemma partialSum_a_isBigO : partialSum a =O[atTop] (fun x : ℝ => x ^ (3 / 4 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hsplit : partialSum a x = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a1 n) + partialSum a2 x := by
    unfold partialSum a
    exact Finset.sum_add_distrib
  rw [hsplit, partialSum_a2_eq]
  have h1 := partialSum_a1_nonneg ⌊x⌋₊
  have h2 := partialSum_a1_le ⌊x⌋₊
  have h3 := S2_nonneg ⌊x⌋₊
  have h4 := S2_le_two_rpow ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hrpow : (⌊x⌋₊ : ℝ) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by norm_num)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  linarith

-- Block Dirichlet sums B_k(s) and analytic continuation D₂(s)
private noncomputable def B (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 (H k),
    ((((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s)))

private noncomputable def D2 (s : ℂ) : ℂ := ∑' k : ℕ, B k s

private noncomputable def D (s : ℂ) : ℂ := riemannZeta (s + (1 / 4 : ℂ)) + D2 s

private lemma norm_cpow_sub_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {s : ℂ} (hs : -1 ≤ s.re) :
    ‖((u : ℂ) ^ (-s)) - ((v : ℂ) ^ (-s))‖ ≤ ‖s‖ * u ^ (-s.re - 1) * (v - u) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-s * (Real.log t : ℂ))
  let f' : ℝ → ℂ := fun t => Complex.exp (-s * (Real.log t : ℂ)) * (-s * ((t⁻¹ : ℝ) : ℂ))
  have hderiv : ∀ t ∈ Set.Icc u v, HasDerivWithinAt f (f' t) (Set.Icc u v) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t := h1.ofReal_comp
    have h3 : HasDerivAt (fun x : ℝ => -s * (Real.log x : ℂ)) (-s * ((t⁻¹ : ℝ) : ℂ)) t :=
      h2.const_mul (-s)
    exact h3.cexp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico u v, ‖f' t‖ ≤ ‖s‖ * u ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    dsimp only [f']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hre : (-s * (Real.log t : ℂ)).re = -s.re * Real.log t := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_eq : Real.exp (-s.re * Real.log t) * t⁻¹ = t ^ (-s.re - 1) := by
      rw [Real.rpow_def_of_pos ht0, sub_eq_add_neg, mul_add, Real.exp_add,
        mul_neg_one, Real.exp_neg, Real.exp_log ht0]
      ring_nf
    have hmul_eq : Real.exp (-s.re * Real.log t) * (‖s‖ * t⁻¹) = ‖s‖ * t ^ (-s.re - 1) := by
      rw [← hexp_eq]; ring
    rw [hmul_eq]
    have hanti : t ^ (-s.re - 1) ≤ u ^ (-s.re - 1) := by
      have h1 : u ^ (s.re + 1) ≤ t ^ (s.re + 1) :=
        Real.rpow_le_rpow hu.le ht.1 (by linarith)
      have hneg : ∀ y : ℝ, 0 < y → y ^ (-s.re - 1) = (y ^ (s.re + 1))⁻¹ := fun y hy => by
        rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring, Real.rpow_neg hy.le]
      rw [hneg t ht0, hneg u hu]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu _) h1
    gcongr
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound v ⟨huv, le_rfl⟩
  have hfu : f u = (u : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
    dsimp only [f]
    congr 1; ring
  have hfv : f v = (v : ℂ) ^ (-s) := by
    have hv : 0 < v := lt_of_lt_of_le hu huv
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'), ← Complex.ofReal_log hv.le]
    dsimp only [f]
    congr 1; ring
  rw [hfu, hfv, norm_sub_rev] at hmvt
  exact hmvt

private lemma norm_B_le {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ) :
    ‖B k s‖ ≤ ‖s‖ * (2 : ℝ) ^ (12 - 7 * (s.re + 1)) * ((2 : ℝ) ^ (2 - 4 * s.re)) ^ k := by
  unfold B
  have hterm : ∀ j ∈ Finset.Icc 1 (H k),
      ‖(((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s))‖ ≤
        ‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ) := by
    intro j hj
    set u : ℝ := ((N k - H k + j : ℕ) : ℝ)
    set v : ℝ := ((N k + j : ℕ) : ℝ)
    have hu : 0 < u := by
      have := N_sub_H_pos k; positivity
    have huv : u ≤ v := by
      have := H_lt_N k
      dsimp only [u, v]
      exact_mod_cast (show N k - H k + j ≤ N k + j by omega)
    have hdiff : v - u = (H k : ℝ) := by
      have := H_lt_N k
      dsimp only [u, v]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
      ring
    have hm := norm_cpow_sub_le hu huv (by linarith)
    have hbase : ((N k - H k : ℕ) : ℝ) ≤ u := by
      dsimp only [u]
      exact_mod_cast (show N k - H k ≤ N k - H k + j by omega)
    have hbase_pos : (0 : ℝ) < ((N k - H k : ℕ) : ℝ) := by
      exact_mod_cast N_sub_H_pos k
    have hanti : u ^ (-s.re - 1) ≤ ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) := by
      have h1 : ((N k - H k : ℕ) : ℝ) ^ (s.re + 1) ≤ u ^ (s.re + 1) :=
        Real.rpow_le_rpow hbase_pos.le hbase (by linarith)
      have hneg : ∀ y : ℝ, 0 < y → y ^ (-s.re - 1) = (y ^ (s.re + 1))⁻¹ := fun y hy => by
        rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring, Real.rpow_neg hy.le]
      rw [hneg u hu, hneg _ hbase_pos]
      exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos _) h1
    have hcast_u : (u : ℂ) = ((N k - H k + j : ℕ) : ℂ) := by dsimp only [u]; norm_cast
    have hcast_v : (v : ℂ) = ((N k + j : ℕ) : ℂ) := by dsimp only [v]; norm_cast
    rw [hcast_u, hcast_v, hdiff] at hm
    calc ‖((N k - H k + j : ℕ) : ℂ) ^ (-s) - ((N k + j : ℕ) : ℂ) ^ (-s)‖
        ≤ ‖s‖ * u ^ (-s.re - 1) * (H k : ℝ) := hm
      _ ≤ ‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ) := by gcongr
  have hsum : ‖∑ j ∈ Finset.Icc 1 (H k),
      ((((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s)))‖ ≤
      (H k : ℝ) * (‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ)) := by
    calc ‖∑ j ∈ Finset.Icc 1 (H k),
          ((((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s)))‖
        ≤ ∑ j ∈ Finset.Icc 1 (H k),
          ‖(((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 (H k),
          (‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (H k : ℝ) * (‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp [nsmul_eq_mul]
  have hbase_ge : (2 : ℝ) ^ (4 * k + 7) ≤ ((N k - H k : ℕ) : ℝ) := by
    have h4 := four_mul_H_le_N k
    have h2 : 2 * 2 ^ (4 * k + 7) = N k := by
      unfold N
      rw [show 4 * k + 8 = (4 * k + 7) + 1 by omega, pow_succ]
      ring
    have hnat : 2 ^ (4 * k + 7) ≤ N k - H k := by omega
    exact_mod_cast hnat
  have hpow_le : ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * k + 7) := by positivity
    have h1 : ((2 : ℝ) ^ (4 * k + 7)) ^ (s.re + 1) ≤ ((N k - H k : ℕ) : ℝ) ^ (s.re + 1) :=
      Real.rpow_le_rpow hpos.le hbase_ge (by linarith)
    have hneg : ∀ y : ℝ, 0 < y → y ^ (-s.re - 1) = (y ^ (s.re + 1))⁻¹ := fun y hy => by
      rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring, Real.rpow_neg hy.le]
    rw [hneg _ (by exact_mod_cast N_sub_H_pos k), hneg _ hpos]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) h1
  have hHsq : (H k : ℝ) * (H k : ℝ) = (2 : ℝ) ^ ((6 * k + 12 : ℕ) : ℝ) := by
    unfold H
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Real.rpow_natCast]
    congr 1; omega
  have hpow_simp : ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1) =
      (2 : ℝ) ^ (((4 * k + 7 : ℕ) : ℝ) * (-s.re - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have halg : (H k : ℝ) * (‖s‖ * ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1) * (H k : ℝ)) =
      ‖s‖ * (2 : ℝ) ^ (12 - 7 * (s.re + 1)) * ((2 : ℝ) ^ (2 - 4 * s.re)) ^ k := by
    have hmul : (H k : ℝ) * (‖s‖ * ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1) * (H k : ℝ)) =
        ‖s‖ * (((H k : ℝ) * (H k : ℝ)) * ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1)) := by ring
    rw [hmul, hHsq, hpow_simp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (2 - 4 * s.re)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    push_cast
    ring
  calc ‖∑ j ∈ Finset.Icc 1 (H k),
        ((((N k - H k + j : ℕ) : ℂ) ^ (-s)) - (((N k + j : ℕ) : ℂ) ^ (-s)))‖
      ≤ (H k : ℝ) * (‖s‖ * ((N k - H k : ℕ) : ℝ) ^ (-s.re - 1) * (H k : ℝ)) := hsum
    _ ≤ (H k : ℝ) * (‖s‖ * ((2 : ℝ) ^ (4 * k + 7)) ^ (-s.re - 1) * (H k : ℝ)) := by gcongr
    _ = ‖s‖ * (2 : ℝ) ^ (12 - 7 * (s.re + 1)) * ((2 : ℝ) ^ (2 - 4 * s.re)) ^ k := halg

private lemma B_differentiable (k : ℕ) : Differentiable ℂ (B k) := by
  unfold B
  refine Differentiable.fun_sum fun j _ => ?_
  have h1 : 0 < (((N k - H k + j : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    have := N_sub_H_pos k
    positivity
  have h2 : 0 < (((N k + j : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    have := N_pos k
    positivity
  have hd1 : Differentiable ℂ (fun s : ℂ => ((N k - H k + j : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl h1)
  have hd2 : Differentiable ℂ (fun s : ℂ => ((N k + j : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl h2)
  exact hd1.sub hd2

private lemma D2_analyticAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : AnalyticAt ℂ D2 s₀ := by
  set σ : ℝ := (1 / 2 + s₀.re) / 2
  set rad : ℝ := s₀.re - σ
  have hσ_gt : 1 / 2 < σ := by dsimp only [σ]; linarith
  have hrad_pos : 0 < rad := by dsimp only [rad, σ]; linarith
  set C : ℝ := (‖s₀‖ + rad) * (2 : ℝ) ^ (12 - 7 * (σ + 1))
  set q : ℝ := (2 : ℝ) ^ (2 - 4 * σ)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    calc (2 : ℝ) ^ (2 - 4 * σ) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hu : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left C
  have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ rad → ‖B k w‖ ≤ C * q ^ k := by
    intro k w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : σ < w.re := by
      have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm (w - s₀)
      rw [Complex.sub_re] at h1
      have h2 := (abs_le.mp h1).1
      dsimp only [rad] at hw
      linarith
    have hnorm : ‖w‖ ≤ ‖s₀‖ + rad := by
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ rad + ‖s₀‖ := by linarith
        _ = ‖s₀‖ + rad := by ring
    have hB := norm_B_le (lt_trans hσ_gt hre) k
    have h1 : (2 : ℝ) ^ (12 - 7 * (w.re + 1)) ≤ (2 : ℝ) ^ (12 - 7 * (σ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (2 - 4 * w.re) ≤ q :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : ((2 : ℝ) ^ (2 - 4 * w.re)) ^ k ≤ q ^ k :=
      pow_le_pow_left₀ (by positivity) h2 k
    calc ‖B k w‖
        ≤ ‖w‖ * (2 : ℝ) ^ (12 - 7 * (w.re + 1)) * ((2 : ℝ) ^ (2 - 4 * w.re)) ^ k := hB
      _ ≤ (‖s₀‖ + rad) * (2 : ℝ) ^ (12 - 7 * (σ + 1)) * q ^ k := by gcongr
  have hdiff : DifferentiableOn ℂ D2 (Metric.ball s₀ rad) :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (B_differentiable k).differentiableOn)
      Metric.isOpen_ball hbound
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrad_pos))

private lemma B_summable {s : ℂ} (hs : 1 / 2 < s.re) : Summable (fun k : ℕ => B k s) := by
  set q : ℝ := (2 : ℝ) ^ (2 - 4 * s.re)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    calc (2 : ℝ) ^ (2 - 4 * s.re) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hu : Summable (fun k : ℕ => (‖s‖ * (2 : ℝ) ^ (12 - 7 * (s.re + 1))) * q ^ k) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left _
  exact Summable.of_norm_bounded hu (fun k => norm_B_le hs k)

private lemma sum_a2_block_eq (s : ℂ) (k : ℕ) :
    (∑ n ∈ Finset.Ico (N k - H k) (N k), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) +
    (∑ n ∈ Finset.Ico (N k) (N k + H k), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = B k s := by
  have hup : (∑ n ∈ Finset.Ico (N k - H k) (N k), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      ∑ j ∈ Finset.Icc 1 (H k), ((N k - H k + j : ℕ) : ℂ) ^ (-s) := by
    refine Finset.sum_nbij' (fun n => n + 1 - (N k - H k)) (fun j => N k - H k + j - 1)
      (fun n hn => ?_) (fun j hj => ?_) (fun n hn => ?_) (fun j hj => ?_) (fun n hn => ?_)
    · rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; have := H_lt_N k; omega
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; have := H_lt_N k; omega
    · rw [Finset.mem_Ico] at hn; omega
    · rw [Finset.mem_Icc] at hj; omega
    · rw [Finset.mem_Ico] at hn
      rw [a2_up (k := k) (by omega) (by omega)]
      have hEq : N k - H k + (n + 1 - (N k - H k)) = n + 1 := by omega
      rw [hEq, Complex.ofReal_one, one_div, Complex.cpow_neg]
  have hdown : (∑ n ∈ Finset.Ico (N k) (N k + H k), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      ∑ j ∈ Finset.Icc 1 (H k), -(((N k + j : ℕ) : ℂ) ^ (-s)) := by
    refine Finset.sum_nbij' (fun n => n + 1 - N k) (fun j => N k + j - 1)
      (fun n hn => ?_) (fun j hj => ?_) (fun n hn => ?_) (fun j hj => ?_) (fun n hn => ?_)
    · rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hn; omega
    · rw [Finset.mem_Icc] at hj; omega
    · rw [Finset.mem_Ico] at hn
      rw [a2_down (k := k) (by omega) (by omega)]
      have hEq : N k + (n + 1 - N k) = n + 1 := by omega
      rw [hEq, Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div, Complex.cpow_neg]
  rw [hup, hdown, ← Finset.sum_add_distrib]
  simp only [B, sub_eq_add_neg]

private lemma sum_a2_range_block (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (N K + H K), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      ∑ k ∈ Finset.range (K + 1), B k s := by
  induction K with
  | zero =>
    have h1 := Finset.sum_range_add_sum_Ico
      (fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (Nat.sub_le (N 0) (H 0))
    have h2 := Finset.sum_range_add_sum_Ico
      (fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (Nat.le_add_right (N 0) (H 0))
    have hzero : (∑ n ∈ Finset.range (N 0 - H 0), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' := Finset.mem_range.mp hn
      have hout : ∀ k : ℕ, ¬ (N k - H k < n + 1 ∧ n + 1 ≤ N k + H k) := by
        intro k ⟨hk1, _⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · omega
        · have := block_lt_of_lt (Nat.pos_of_ne_zero hk0); omega
      rw [a2_zero_of_outside hout]; simp
    rw [← h2, ← h1, hzero, zero_add, sum_a2_block_eq, Finset.sum_range_one]
  | succ K ih =>
    have hgap := block_gap K
    have h1 := Finset.sum_range_add_sum_Ico
      (fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) hgap.le
    have h2 := Finset.sum_range_add_sum_Ico
      (fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (Nat.sub_le (N (K + 1)) (H (K + 1)))
    have h3 := Finset.sum_range_add_sum_Ico
      (fun n => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (Nat.le_add_right (N (K + 1)) (H (K + 1)))
    have hzero : (∑ n ∈ Finset.Ico (N K + H K) (N (K + 1) - H (K + 1)),
        (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hout : ∀ k : ℕ, ¬ (N k - H k < n + 1 ∧ n + 1 ≤ N k + H k) := by
        intro k ⟨hk1, hk2⟩
        rcases le_or_gt k K with hle | hgt
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · omega
          · have hlt' := block_lt_of_lt hlt
            have hHN := H_lt_N K
            omega
        · have hge : K + 1 ≤ k := by omega
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have hlt' := block_lt_of_lt hlt
            have hHN := H_lt_N (K + 1)
            omega
      rw [a2_zero_of_outside hout]; simp
    rw [← h3, ← h2, ← h1, ih, hzero, add_zero, add_assoc, sum_a2_block_eq, ← Finset.sum_range_succ]

private lemma hasSum_a2_D2 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (D2 s) := by
  have hsum_norm : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s.re) := by
    have h := Real.summable_one_div_nat_rpow.mpr hs
    exact (summable_nat_add_iff 1).mpr h
  have hsumm : Summable (fun n : ℕ => (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    refine Summable.of_norm_bounded hsum_norm fun n => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    exact div_le_div_of_nonneg_right (a2_abs_le_one (n + 1)) (by positivity)
  have hTend_lhs : Tendsto (fun K : ℕ =>
      ∑ n ∈ Finset.range (N K + H K), (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 (∑' n : ℕ, (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat
    have hNH : Tendsto (fun K : ℕ => N K + H K) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun K hK => ?_⟩
      have hpow : K < 2 ^ K := Nat.lt_two_pow_self
      have hN : 2 ^ K ≤ N K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact h1.comp hNH
  have hTend_rhs : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), B k s)
      atTop (𝓝 (D2 s)) := by
    have hB := (B_summable (s := s) (by linarith)).hasSum.tendsto_sum_nat
    exact hB.comp (tendsto_add_atTop_nat 1)
  have hEq_fun : (fun K : ℕ => ∑ n ∈ Finset.range (N K + H K),
      (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      fun K : ℕ => ∑ k ∈ Finset.range (K + 1), B k s := funext (sum_a2_range_block s)
  rw [hEq_fun] at hTend_lhs
  have hEq : (∑' n : ℕ, (a2 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = D2 s :=
    tendsto_nhds_unique hTend_lhs hTend_rhs
  rw [← hEq]
  exact hsumm.hasSum

private lemma hasSum_a1_zeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (a1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (riemannZeta (s + (1 / 4 : ℂ))) := by
  have hs' : 1 < (s + (1 / 4 : ℂ)).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  have hterm : ∀ n : ℕ, (a1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s =
      1 / ((n : ℂ) + 1) ^ (s + (1 / 4 : ℂ)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    unfold a1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h1 : ((((n + 1 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) ^ (-(1 / 4 : ℂ)) := by
      rw [Complex.ofReal_cpow hpos.le]
      congr 1
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    calc ((((n + 1 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s
        = ((n + 1 : ℕ) : ℂ) ^ (-(1 / 4 : ℂ)) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
          rw [h1, div_eq_mul_inv, ← Complex.cpow_neg]
      _ = ((n + 1 : ℕ) : ℂ) ^ (-(s + (1 / 4 : ℂ))) := by
          rw [← Complex.cpow_add _ _ hne]
          congr 1; ring
      _ = 1 / ((n : ℂ) + 1) ^ (s + (1 / 4 : ℂ)) := by
          rw [hcast, Complex.cpow_neg, ← one_div]
  simp_rw [hterm]
  have hsumm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s + (1 / 4 : ℂ))) := by
    have h := (Complex.summable_one_div_nat_cpow).mpr hs'
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  exact hsumm.hasSum

private lemma zeta_shift_analyticAt {s : ℂ} (hs : s ≠ (3 / 4 : ℂ)) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (z + (1 / 4 : ℂ))) s := by
  have hne : s + (1 / 4 : ℂ) ≠ 1 := by
    intro h
    apply hs
    linear_combination h
  have hopen : IsOpen {z : ℂ | z + (1 / 4 : ℂ) ≠ 1} :=
    isOpen_ne.preimage (continuous_id.add continuous_const)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => riemannZeta (z + (1 / 4 : ℂ)))
      {z : ℂ | z + (1 / 4 : ℂ) ≠ 1} := by
    intro z hz
    exact ((differentiableAt_riemannZeta hz).comp z
      (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hne)

private lemma zeta_shift_meromorphicAt_three_fourths :
    MeromorphicAt (fun z : ℂ => riemannZeta (z + (1 / 4 : ℂ))) (3 / 4 : ℂ) := by
  refine ⟨2, ?_⟩
  let g : ℂ → ℂ := fun z =>
    ((z - (3 / 4 : ℂ)) ^ 2 * completedRiemannZeta₀ (z + 1 / 4) -
      (z - (3 / 4 : ℂ)) ^ 2 / (z + 1 / 4) + (z - (3 / 4 : ℂ))) /
    ((Real.pi : ℂ) ^ (-(z + 1 / 4) / 2) * Complex.Gamma ((z + 1 / 4) / 2))
  have hg_eq : ∀ z ∈ Metric.ball (3 / 4 : ℂ) (1 / 4),
      (z - (3 / 4 : ℂ)) ^ 2 • riemannZeta (z + 1 / 4) = g z := by
    intro z hz
    rw [smul_eq_mul]
    by_cases hz34 : z = 3 / 4
    · subst hz34
      simp [g]
    · have hre : 1 / 2 < z.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (z - 3 / 4))).1
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.re_ofNat] at h1
        linarith
      have hne0 : z + (1 / 4 : ℂ) ≠ 0 := by
        intro h0
        have h := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.zero_re] at h
        linarith
      rw [riemannZeta_eq_completedRiemannZeta₀ hne0]
      dsimp only [g]
      have hrel : 1 - (z + (1 / 4 : ℂ)) = -(z - (3 / 4 : ℂ)) := by ring
      rw [mul_div_assoc', hrel]
      congr 1
      have hne34 : z - (3 / 4 : ℂ) ≠ 0 := sub_ne_zero.mpr hz34
      have hinv : (z - (3 / 4 : ℂ)) ^ 2 * (1 / -(z - (3 / 4 : ℂ))) = -(z - (3 / 4 : ℂ)) := by
        rw [div_neg, mul_neg, sq, mul_assoc, mul_one_div_cancel hne34, mul_one]
      rw [mul_sub, mul_sub, hinv, mul_one_div]
      ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (3 / 4 : ℂ) (1 / 4)) := by
    intro z hz
    have hre : 1 / 2 < z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (z - 3 / 4))).1
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.re_ofNat] at h1
      linarith
    have hre_add : 3 / 4 < (z + (1 / 4 : ℂ)).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    have hne0 : z + (1 / 4 : ℂ) ≠ 0 := by
      intro h0
      have h := congrArg Complex.re h0
      simp only [Complex.zero_re] at h
      linarith
    have hre_half : 0 < ((z + (1 / 4 : ℂ)) / 2).re := by
      simp only [Complex.div_ofNat_re]
      linarith
    have hgamma_ne_neg : ∀ m : ℕ, (z + (1 / 4 : ℂ)) / 2 ≠ -m := by
      intro m hm
      have h := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hgamma_ne : Complex.Gamma ((z + (1 / 4 : ℂ)) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hre_half
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi_re : 0 < ((Real.pi : ℂ)).re := by simp [Real.pi_pos]
    have hden_ne : (Real.pi : ℂ) ^ (-(z + (1 / 4 : ℂ)) / 2) *
        Complex.Gamma ((z + (1 / 4 : ℂ)) / 2) ≠ 0 :=
      mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _) hgamma_ne
    have hd_num : DifferentiableAt ℂ (fun w : ℂ =>
        (w - (3 / 4 : ℂ)) ^ 2 * completedRiemannZeta₀ (w + 1 / 4) -
          (w - (3 / 4 : ℂ)) ^ 2 / (w + 1 / 4) + (w - (3 / 4 : ℂ))) z := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => w - (3 / 4 : ℂ)) z :=
        differentiableAt_id.sub (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => w + (1 / 4 : ℂ)) z :=
        differentiableAt_id.add (differentiableAt_const _)
      have h3 : DifferentiableAt ℂ (fun w : ℂ => completedRiemannZeta₀ (w + 1 / 4)) z :=
        (differentiable_completedZeta₀ _).comp z h2
      exact (((h1.pow 2).mul h3).sub ((h1.pow 2).div h2 hne0)).add h1
    have hd_den : DifferentiableAt ℂ (fun w : ℂ =>
        (Real.pi : ℂ) ^ (-(w + (1 / 4 : ℂ)) / 2) * Complex.Gamma ((w + (1 / 4 : ℂ)) / 2)) z := by
      have h2 : DifferentiableAt ℂ (fun w : ℂ => w + (1 / 4 : ℂ)) z :=
        differentiableAt_id.add (differentiableAt_const _)
      have hpi_diff : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + (1 / 4 : ℂ)) / 2)) z :=
        (differentiableAt_const _).cpow (h2.neg.div_const 2) (Or.inl hpi_re)
      have hgamma_diff : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + (1 / 4 : ℂ)) / 2)) z :=
        (Complex.differentiableAt_Gamma _ hgamma_ne_neg).comp z (h2.div_const 2)
      exact hpi_diff.mul hgamma_diff
    exact (hd_num.div hd_den hden_ne).differentiableWithinAt
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - (3 / 4 : ℂ)) ^ 2 • riemannZeta (z + 1 / 4))
      (Metric.ball (3 / 4 : ℂ) (1 / 4)) :=
    hg_diff.congr hg_eq
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

end MO476403Proof

open MO476403Proof in
theorem OMA.solution : type_of% @OMA.S_mo_476403.main := by
  refine ⟨a, 3 / 4, 1, D, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, one_ne_zero, ?_, ?_⟩
  · -- a =O[atTop] 1
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.Eventually.of_forall fun n => ?_⟩
    simpa [Real.norm_eq_abs] using a_abs_le_two n
  · -- ∀ ε > 0, a =O[atTop] n^ε
    intro ε hε
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow h1 hε.le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    linarith [a_abs_le_two n]
  · -- partialSum a =O[atTop] x^(3/4)
    exact partialSum_a_isBigO
  · -- HasSum for Re(s) > 1
    intro s hs
    have h1 := hasSum_a1_zeta hs
    have h2 := hasSum_a2_D2 hs
    have hadd := h1.add h2
    refine hadd.congr_fun fun n => ?_
    unfold a
    push_cast
    ring
  · -- MeromorphicAt D s for Re(s) ≥ 3/4
    intro s hs
    have hD2 : MeromorphicAt D2 s := (D2_analyticAt (by linarith)).meromorphicAt
    by_cases h34 : s = (3 / 4 : ℂ)
    · subst h34
      exact zeta_shift_meromorphicAt_three_fourths.add hD2
    · exact (zeta_shift_analyticAt h34).meromorphicAt.add hD2
  · -- AnalyticAt ℂ D s for Re(s) ≥ 3/4, s ≠ 3/4
    intro s hs hne
    have hne' : s ≠ (3 / 4 : ℂ) := by simpa using hne
    exact (zeta_shift_analyticAt hne').add (D2_analyticAt (by linarith))
  · -- Residue 1 at s = 3/4
    have hshift : Tendsto (fun s : ℂ => s + (1 / 4 : ℂ)) (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun s : ℂ => s + (1 / 4 : ℂ)) ((3 / 4 : ℝ) : ℂ) :=
          continuousAt_id.add continuousAt_const
        have hval : ((3 / 4 : ℝ) : ℂ) + (1 / 4 : ℂ) = 1 := by push_cast; norm_num
        have ht : Tendsto (fun s : ℂ => s + (1 / 4 : ℂ)) (𝓝 ((3 / 4 : ℝ) : ℂ)) (𝓝 1) := by
          have := hcont.tendsto
          rwa [hval] at this
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        intro h1
        apply hs
        push_cast
        linear_combination h1
    have hzeta : Tendsto (fun s : ℂ => (s - ((3 / 4 : ℝ) : ℂ)) * riemannZeta (s + (1 / 4 : ℂ)))
        (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) (𝓝 1) := by
      have h := riemannZeta_residue_one.comp hshift
      refine h.congr fun s => ?_
      simp only [Function.comp_apply]
      congr 1
      push_cast; ring
    have hD2_cont : ContinuousAt D2 ((3 / 4 : ℝ) : ℂ) :=
      (D2_analyticAt (by norm_num)).continuousAt
    have hD2 : Tendsto (fun s : ℂ => (s - ((3 / 4 : ℝ) : ℂ)) * D2 s)
        (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℂ => s - ((3 / 4 : ℝ) : ℂ))
          (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun s : ℂ => s - ((3 / 4 : ℝ) : ℂ)) ((3 / 4 : ℝ) : ℂ) :=
          continuousAt_id.sub continuousAt_const
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul (hD2_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have hsum := hzeta.add hD2
    rw [add_zero] at hsum
    refine hsum.congr fun s => ?_
    unfold D
    ring
  · -- ¬ Tendsto (partialSum a x / ((1 / (3/4)) * x^(3/4))) atTop (𝓝 1)
    intro htend
    have hN_tend : Tendsto (fun k : ℕ => (N k : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt b
      refine ⟨m, fun k hk => ?_⟩
      have h1 : m ≤ N k := by
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        have hpow : 2 ^ k ≤ N k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : (m : ℝ) ≤ (N k : ℝ) := by exact_mod_cast h1
      linarith
    have hsub := htend.comp hN_tend
    have hge : ∀ k : ℕ, (3 / 2 : ℝ) ≤
        partialSum a (N k : ℝ) / ((1 / (3 / 4 : ℝ)) * (N k : ℝ) ^ (3 / 4 : ℝ)) := by
      intro k
      have hsplit : partialSum a (N k : ℝ) =
          (∑ n ∈ Finset.Icc 1 (N k), a1 n) + (H k : ℝ) := by
        have hfl : ⌊(N k : ℝ)⌋₊ = N k := Nat.floor_natCast (N k)
        unfold partialSum a
        rw [Finset.sum_add_distrib, ← show partialSum a2 (N k : ℝ) =
          ∑ n ∈ Finset.Icc 1 ⌊(N k : ℝ)⌋₊, a2 n from rfl,
          partialSum_a2_eq, hfl, S2_at_N]
      rw [hsplit]
      have ha1_lb := partialSum_a1_ge (N k)
      have hNk1 : (N k : ℝ) ^ (3 / 4 : ℝ) ≤ ((N k + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ _) (by norm_num)
      have hH_ge : (64 : ℝ) ≤ (H k : ℝ) := by
        have h1 : 64 ≤ H k := by
          unfold H
          calc 64 = 2 ^ 6 := by decide
            _ ≤ 2 ^ (3 * k + 6) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast h1
      have hH_eq := H_eq_N_rpow k
      have hden_pos : 0 < (1 / (3 / 4 : ℝ)) * (N k : ℝ) ^ (3 / 4 : ℝ) := by
        have := N_pos k; positivity
      rw [le_div_iff₀ hden_pos]
      linarith
    have hlim_ge : (3 / 2 : ℝ) ≤ 1 :=
      ge_of_tendsto hsub (Filter.Eventually.of_forall hge)
    norm_num at hlim_ge
