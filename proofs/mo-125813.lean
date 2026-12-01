import OMAStatements.S_mo_125813

namespace OMA.S_mo_125813.Proof

open MeasureTheory Filter

private noncomputable def g (s u : ℝ) : ℝ :=
  if 0 < u then u ^ (-s) * Real.sin u ^ 2 else 0

private lemma g_nonneg (s u : ℝ) : 0 ≤ g s u := by
  unfold g
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.le _) (sq_nonneg _)
  · exact le_rfl

private lemma g_le_rpow_neg {s u : ℝ} (hu : 0 ≤ u) : g s u ≤ u ^ (-s) := by
  unfold g
  split_ifs with h
  · calc u ^ (-s) * Real.sin u ^ 2 ≤ u ^ (-s) * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one u) (Real.rpow_nonneg hu _)
      _ = u ^ (-s) := mul_one _
  · exact Real.rpow_nonneg hu _

private lemma g_le_rpow_two_sub {s u : ℝ} (hu : 0 < u) : g s u ≤ u ^ (2 - s) := by
  unfold g
  rw [if_pos hu]
  have hsin : Real.sin u ^ 2 ≤ u ^ 2 := by
    have h : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
    rw [← sq_abs (Real.sin u), ← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc u ^ (-s) * Real.sin u ^ 2 ≤ u ^ (-s) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hu.le _)
    _ = u ^ (-s) * u ^ (2 : ℝ) := by norm_cast
    _ = u ^ (-s + 2) := (Real.rpow_add hu (-s) 2).symm
    _ = u ^ (2 - s) := by rw [show -s + 2 = 2 - s by ring]

private lemma g_continuousOn (s : ℝ) : ContinuousOn (g s) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-s) * Real.sin u ^ 2) (Set.Ioi 0) := by
    refine ContinuousOn.mul ?_ (Real.continuous_sin.continuousOn.pow 2)
    intro u hu
    exact (Real.continuousAt_rpow_const u (-s) (Or.inl (Set.mem_Ioi.mp hu).ne')).continuousWithinAt
  refine hcont.congr fun u hu => ?_
  simp [g, Set.mem_Ioi.mp hu]

private lemma g_integrableOn_Ioi {s : ℝ} (hs2 : 2 < s) (hs3 : s < 3) :
    IntegrableOn (g s) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u 1 with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr h
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun u : ℝ => u ^ (2 - s)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    refine hint.mono' ?_ ?_
    · exact (g_continuousOn s).mono (fun u hu => hu.1) |>.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (g_nonneg s u)]
      exact g_le_rpow_two_sub hu.1
  · have hint : IntegrableOn (fun u : ℝ => u ^ (-s)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hint.mono' ?_ ?_
    · exact ((g_continuousOn s).mono (fun u (hu : u ∈ Set.Ioi 1) =>
        lt_trans zero_lt_one hu)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (g_nonneg s u)]
      exact g_le_rpow_neg (lt_trans zero_lt_one hu).le

private lemma g_integral_pos {s : ℝ} (hs2 : 2 < s) (hs3 : s < 3) :
    0 < ∫ u in Set.Ioi 0, g s u := by
  have hint : IntegrableOn (g s) (Set.Ioi 0) := g_integrableOn_Ioi hs2 hs3
  have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Ioi 0 := fun u hu => by
    rw [Set.mem_Ioc] at hu
    exact Set.mem_Ioi.mpr (by linarith only [hu.1])
  have hpos_int : 0 < ∫ u in (1 / 2 : ℝ)..1, g s u := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    · exact (g_continuousOn s).mono fun u hu => by
        rw [Set.mem_Icc] at hu
        exact Set.mem_Ioi.mpr (by linarith only [hu.1])
    · intro u _
      exact g_nonneg s u
    · refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, ?_⟩
      unfold g
      rw [if_pos (by norm_num)]
      have hsin : 0 < Real.sin (1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos hsin)
  rw [intervalIntegral.integral_of_le (by norm_num)] at hpos_int
  have hle : ∫ u in Set.Ioc (1 / 2 : ℝ) 1, g s u ≤ ∫ u in Set.Ioi 0, g s u := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact g_nonneg s u
  linarith

private lemma antitone_rpow_step_le {p a b : ℝ} (hp : p < 0) (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * b ^ p ≤ ∫ u in a..b, u ^ p := by
  have hint : IntervalIntegrable (fun u : ℝ => u ^ p) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro u hu
    exact (Real.continuousAt_rpow_const u p (Or.inl (lt_of_lt_of_le ha hu.1).ne')).continuousWithinAt
  have hconst : (b - a) * b ^ p = ∫ _ in a..b, b ^ p := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu => ?_
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hu.1) hu.2 hp.le

private lemma S1_bound {s x δ : ℝ} (hs2 : 2 < s) (hs3 : s < 3) (hx_pos : 0 < x)
    (N₁ : ℕ) (hN₁_pos : 1 ≤ N₁) (hN₁_lt : ((N₁ - 1 : ℕ) : ℝ) * x < δ) :
    ∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x) ≤ δ ^ (3 - s) / (3 - s) := by
  let a : ℝ := ((N₁ - 1 : ℕ) : ℝ) * x
  have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hx_pos.le
  have hterm : ∀ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x) ≤
      if n = 0 then 0 else ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g]
    · rw [if_neg hn0]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hsub_eq : (n : ℝ) * x - ((n - 1 : ℕ) : ℝ) * x = x := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      rcases eq_or_lt_of_le hn1 with rfl | hgt
      · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
        calc x * g s x
            ≤ x * x ^ (2 - s) := mul_le_mul_of_nonneg_left (g_le_rpow_two_sub hx_pos) hx_pos.le
          _ = x ^ (3 - s) := by
              have hmul : x ^ (1 : ℝ) * x ^ (2 - s) = x ^ (3 - s) := by
                rw [← Real.rpow_add hx_pos, show (1 : ℝ) + (2 - s) = 3 - s by ring]
              rw [Real.rpow_one] at hmul
              exact hmul
          _ ≤ x ^ (3 - s) / (3 - s) :=
              le_div_self (Real.rpow_nonneg hx_pos.le _) (by linarith) (by linarith)
          _ = ∫ u in (0 : ℝ)..x, u ^ (2 - s) := by
              rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
                show 2 - s + 1 = 3 - s by ring]
      · have hpos : 0 < ((n - 1 : ℕ) : ℝ) * x :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hx_pos
        have hle : ((n - 1 : ℕ) : ℝ) * x ≤ (n : ℝ) * x := by
          gcongr; omega
        calc x * g s ((n : ℝ) * x)
            ≤ ((n : ℝ) * x - ((n - 1 : ℕ) : ℝ) * x) * ((n : ℝ) * x) ^ (2 - s) := by
              rw [hsub_eq]
              exact mul_le_mul_of_nonneg_left
                (g_le_rpow_two_sub (mul_pos (Nat.cast_pos.mpr hn1) hx_pos)) hx_pos.le
          _ ≤ ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s) :=
              antitone_rpow_step_le (by linarith) hpos hle
  have hsum1 : ∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x) ≤
      ∑ n ∈ Finset.range N₁,
        if n = 0 then (0 : ℝ) else ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s) :=
    Finset.sum_le_sum hterm
  have htele : (∑ n ∈ Finset.range N₁,
      if n = 0 then (0 : ℝ) else ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s)) =
      ∫ u in (0 : ℝ)..a, u ^ (2 - s) := by
    have hsum_Ico : (∑ n ∈ Finset.range N₁,
        if n = 0 then (0 : ℝ) else ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s)) =
        ∑ n ∈ Finset.Ico 1 N₁, ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s) := by
      rw [← Finset.sum_range_add_sum_Ico _ hN₁_pos]
      have h0 : ∑ n ∈ Finset.range 1,
          (if n = 0 then (0 : ℝ) else ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s)) = 0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_neg (by have := (Finset.mem_Ico.mp hn).1; omega)]
    rw [hsum_Ico]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * x) (f := fun u => u ^ (2 - s)) (n := N₁ - 1)
      (fun k _ => intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hshift : (∑ k ∈ Finset.range (N₁ - 1), ∫ u in ((k : ℝ) * x)..(((k + 1 : ℕ) : ℝ) * x), u ^ (2 - s)) =
        ∑ n ∈ Finset.Ico 1 N₁, ∫ u in (((n - 1 : ℕ) : ℝ) * x)..((n : ℝ) * x), u ^ (2 - s) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Nat.add_comm 1 k]
    rw [← hshift, hadj]
    simp [a]
  have hval : ∫ u in (0 : ℝ)..a, u ^ (2 - s) = a ^ (3 - s) / (3 - s) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show 2 - s + 1 = 3 - s by ring]
  have hpow_le : a ^ (3 - s) / (3 - s) ≤ δ ^ (3 - s) / (3 - s) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ha_nonneg hN₁_lt.le (by linarith)) (by linarith)
  linarith only [hsum1, htele, hval, hpow_le]

private lemma S2_diff_bound {s x δ R η ρ : ℝ} (hx_pos : 0 < x) (hx_ρ : x < ρ)
    (hρ : ∀ u ∈ Set.Icc (δ / 2) (R + 1), ∀ v ∈ Set.Icc (δ / 2) (R + 1),
      dist u v < ρ → dist (g s u) (g s v) < η)
    (hη_pos : 0 < η) (N₁ N₂ : ℕ) (hN₁_pos : 1 ≤ N₁) (hN₂_pos : 1 ≤ N₂) (hN₁_lt_N₂ : N₁ < N₂)
    (hδ2 : δ / 2 ≤ ((N₁ - 1 : ℕ) : ℝ) * x) (hR1 : ((N₂ - 1 : ℕ) : ℝ) * x ≤ R + 1)
    (hδ_pos : 0 < δ) :
    |∑ n ∈ Finset.Ico N₁ N₂, x * g s ((n : ℝ) * x) -
        ∫ u in (((N₁ - 1 : ℕ) : ℝ) * x)..(((N₂ - 1 : ℕ) : ℝ) * x), g s u| ≤
      η * ((((N₂ - 1 : ℕ) : ℝ) * x) - (((N₁ - 1 : ℕ) : ℝ) * x)) := by
  let p := fun k : ℕ => ((N₁ - 1 + k : ℕ) : ℝ) * x
  have hp0 : p 0 = ((N₁ - 1 : ℕ) : ℝ) * x := by simp [p]
  have hpn : p (N₂ - N₁) = ((N₂ - 1 : ℕ) : ℝ) * x := by
    simp only [p]; congr 2; omega
  have hadj_g : (∑ k ∈ Finset.range (N₂ - N₁), ∫ u in p k..p (k + 1), g s u) =
      ∫ u in (((N₁ - 1 : ℕ) : ℝ) * x)..(((N₂ - 1 : ℕ) : ℝ) * x), g s u := by
    rw [← hp0, ← hpn]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    refine ContinuousOn.intervalIntegrable ?_
    have hk_lt : k < N₂ - N₁ := hk
    have hpk_ge : δ / 2 ≤ p k := by
      refine hδ2.trans ?_
      dsimp [p]; gcongr; omega
    have hpk_pos : 0 < p k := lt_of_lt_of_le (by linarith only [hδ_pos]) hpk_ge
    have hpk_le : p k ≤ p (k + 1) := by dsimp [p]; gcongr; omega
    rw [Set.uIcc_of_le hpk_le]
    exact (g_continuousOn s).mono fun u hu => lt_of_lt_of_le hpk_pos hu.1
  have hsum_S2 : ∑ n ∈ Finset.Ico N₁ N₂, x * g s ((n : ℝ) * x) =
      ∑ k ∈ Finset.range (N₂ - N₁), x * g s (p (k + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [p]
    rw [show N₁ - 1 + (k + 1) = N₁ + k by omega]
  rw [hsum_S2, ← hadj_g, ← Finset.sum_sub_distrib]
  have hterm_diff : ∀ k ∈ Finset.range (N₂ - N₁),
      |x * g s (p (k + 1)) - ∫ u in p k..p (k + 1), g s u| ≤ η * x := by
    intro k hk
    have hk_lt : k < N₂ - N₁ := Finset.mem_range.mp hk
    have hpk_le : p k ≤ p (k + 1) := by dsimp [p]; gcongr; omega
    have hsub_eq : p (k + 1) - p k = x := by
      dsimp [p]
      have : ((N₁ - 1 + (k + 1) : ℕ) : ℝ) = ((N₁ - 1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this]; ring
    have hpk_ge_d2 : δ / 2 ≤ p k := by
      refine hδ2.trans ?_
      dsimp [p]; gcongr; omega
    have hpk_pos : 0 < p k := lt_of_lt_of_le (by linarith only [hδ_pos]) hpk_ge_d2
    have hpk1_le_R1 : p (k + 1) ≤ R + 1 := by
      have h1 : N₁ - 1 + (k + 1) ≤ N₂ - 1 := by omega
      have h2 : p (k + 1) ≤ ((N₂ - 1 : ℕ) : ℝ) * x := by dsimp [p]; gcongr
      exact h2.trans hR1
    have hconst : x * g s (p (k + 1)) = ∫ _ in p k..p (k + 1), g s (p (k + 1)) := by
      rw [intervalIntegral.integral_const, hsub_eq, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const]
    · refine (intervalIntegral.abs_integral_le_integral_abs hpk_le).trans ?_
      have hpt : ∀ u ∈ Set.Icc (p k) (p (k + 1)), |g s (p (k + 1)) - g s u| ≤ η := by
        intro u hu
        have hp_mem : p (k + 1) ∈ Set.Icc (δ / 2) (R + 1) :=
          ⟨le_trans hpk_ge_d2 hpk_le, hpk1_le_R1⟩
        have hu_mem : u ∈ Set.Icc (δ / 2) (R + 1) :=
          ⟨le_trans hpk_ge_d2 hu.1, le_trans hu.2 hpk1_le_R1⟩
        have hdist_u : dist (p (k + 1)) u < ρ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          linarith only [hu.1, hsub_eq, hx_ρ]
        exact (hρ (p (k + 1)) hp_mem u hu_mem hdist_u).le
      have hint_abs : IntervalIntegrable (fun u => |g s (p (k + 1)) - g s u|) volume (p k) (p (k + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hpk_le]
        exact (continuousOn_const.sub ((g_continuousOn s).mono fun u hu => lt_of_lt_of_le hpk_pos hu.1)).abs
      have hmono := intervalIntegral.integral_mono_on hpk_le hint_abs intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, hsub_eq, smul_eq_mul] at hmono
      linarith only [hmono]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hpk_le]
      exact (g_continuousOn s).mono fun u hu => lt_of_lt_of_le hpk_pos hu.1
  calc |∑ k ∈ Finset.range (N₂ - N₁), (x * g s (p (k + 1)) - ∫ u in p k..p (k + 1), g s u)|
      ≤ ∑ k ∈ Finset.range (N₂ - N₁), |x * g s (p (k + 1)) - ∫ u in p k..p (k + 1), g s u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (N₂ - N₁), η * x := Finset.sum_le_sum hterm_diff
    _ = ((N₂ - N₁ : ℕ) : ℝ) * (η * x) := by simp
    _ = η * ((((N₂ - 1 : ℕ) : ℝ) * x) - (((N₁ - 1 : ℕ) : ℝ) * x)) := by
        have hsub : ((N₂ - N₁ : ℕ) : ℝ) * x = (((N₂ - 1 : ℕ) : ℝ) * x) - (((N₁ - 1 : ℕ) : ℝ) * x) := by
          rw [Nat.cast_sub hN₁_lt_N₂.le, Nat.cast_sub hN₂_pos, Nat.cast_sub hN₁_pos]
          ring
        nlinarith only [hsub, hη_pos]

private lemma S3_bound {s x R : ℝ} (hs2 : 2 < s) (hx_pos : 0 < x)
    (hsumm_g : Summable (fun n : ℕ => g s ((n : ℝ) * x)))
    (N₂ : ℕ) (hN₂_pos : 1 ≤ N₂) (hR2 : 2 < R)
    (hN₂_m1_ge : R - 1 < ((N₂ - 1 : ℕ) : ℝ) * x) :
    ∑' k : ℕ, x * g s (((k + N₂ : ℕ) : ℝ) * x) ≤ (R - 1) ^ (1 - s) / (s - 1) := by
  let b : ℝ := ((N₂ - 1 : ℕ) : ℝ) * x
  have hb_gt1 : 1 < b := by linarith only [hR2, hN₂_m1_ge]
  have hb_pos : 0 < b := by linarith only [hb_gt1]
  have hN₂_m1_pos : 1 ≤ N₂ - 1 := by
    have h1 : (0 : ℝ) < ((N₂ - 1 : ℕ) : ℝ) := (mul_pos_iff_of_pos_right hx_pos).mp hb_pos
    exact Nat.cast_pos.mp h1
  have hS3_summ : Summable (fun k : ℕ => x * g s (((k + N₂ : ℕ) : ℝ) * x)) :=
    (hsumm_g.comp_injective (fun a b h => by omega)).mul_left x
  have hpartial : ∀ M : ℕ, ∑ k ∈ Finset.range M, x * g s (((k + N₂ : ℕ) : ℝ) * x) ≤
      (R - 1) ^ (1 - s) / (s - 1) := by
    intro M
    let q := fun k : ℕ => ((k + N₂ - 1 : ℕ) : ℝ) * x
    have hq0 : q 0 = b := by simp [q, b]
    have hterm_q : ∀ k ∈ Finset.range M,
        x * g s (((k + N₂ : ℕ) : ℝ) * x) ≤ ∫ u in q k..q (k + 1), u ^ (-s) := by
      intro k _
      have hqk_pos : 0 < q k := by
        have : 1 ≤ k + N₂ - 1 := by omega
        exact mul_pos (Nat.cast_pos.mpr this) hx_pos
      have hqk1_eq : q (k + 1) = ((k + N₂ : ℕ) : ℝ) * x := by dsimp [q]; congr 2; omega
      have hqk_le : q k ≤ q (k + 1) := by dsimp [q]; gcongr; omega
      have hsub_eq : q (k + 1) - q k = x := by
        rw [hqk1_eq]; dsimp [q]
        have : ((k + N₂ : ℕ) : ℝ) = ((k + N₂ - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k + N₂), Nat.cast_one]; ring
        rw [this]; ring
      rw [← hqk1_eq]
      calc x * g s (q (k + 1))
          ≤ (q (k + 1) - q k) * (q (k + 1)) ^ (-s) := by
            rw [hsub_eq]
            exact mul_le_mul_of_nonneg_left (g_le_rpow_neg (le_trans hqk_pos.le hqk_le)) hx_pos.le
        _ ≤ ∫ u in q k..q (k + 1), u ^ (-s) :=
            antitone_rpow_step_le (by linarith only [hs2]) hqk_pos hqk_le
    have hadj_q : ∑ k ∈ Finset.range M, ∫ u in q k..q (k + 1), u ^ (-s) =
        ∫ u in b..q M, u ^ (-s) := by
      rw [← hq0]
      refine intervalIntegral.sum_integral_adjacent_intervals fun k _ => ?_
      refine ContinuousOn.intervalIntegrable ?_
      have hqk_pos : 0 < q k := by
        have : 1 ≤ k + N₂ - 1 := by omega
        exact mul_pos (Nat.cast_pos.mpr this) hx_pos
      have hqk_le : q k ≤ q (k + 1) := by dsimp [q]; gcongr; omega
      rw [Set.uIcc_of_le hqk_le]
      intro u hu
      exact (Real.continuousAt_rpow_const u (-s) (Or.inl (lt_of_lt_of_le hqk_pos hu.1).ne')).continuousWithinAt
    have hqm_ge : b ≤ q M := by dsimp [q, b]; gcongr; omega
    have hval_q : ∫ u in b..q M, u ^ (-s) = (b ^ (1 - s) - (q M) ^ (1 - s)) / (s - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith only [hs2], fun h0 => by
        rw [Set.uIcc_of_le hqm_ge] at h0; linarith only [hb_pos, h0.1]⟩)]
      rw [show -s + 1 = 1 - s by ring]
      have hs1_ne : s - 1 ≠ 0 := by linarith only [hs2]
      have hs1_ne' : 1 - s ≠ 0 := by linarith only [hs2]
      field_simp
      ring
    have hqm_nonneg : 0 ≤ (q M) ^ (1 - s) := Real.rpow_nonneg (le_trans hb_pos.le hqm_ge) _
    have hbound_b : (b ^ (1 - s) - (q M) ^ (1 - s)) / (s - 1) ≤ (R - 1) ^ (1 - s) / (s - 1) := by
      calc (b ^ (1 - s) - (q M) ^ (1 - s)) / (s - 1)
          ≤ b ^ (1 - s) / (s - 1) := div_le_div_of_nonneg_right (by linarith only [hqm_nonneg]) (by linarith only [hs2])
        _ ≤ (R - 1) ^ (1 - s) / (s - 1) := div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by linarith only [hR2]) hN₂_m1_ge.le (by linarith only [hs2]))
            (by linarith only [hs2])
    calc ∑ k ∈ Finset.range M, x * g s (((k + N₂ : ℕ) : ℝ) * x)
        ≤ ∑ k ∈ Finset.range M, ∫ u in q k..q (k + 1), u ^ (-s) := Finset.sum_le_sum hterm_q
      _ = ∫ u in b..q M, u ^ (-s) := hadj_q
      _ = (b ^ (1 - s) - (q M) ^ (1 - s)) / (s - 1) := hval_q
      _ ≤ (R - 1) ^ (1 - s) / (s - 1) := hbound_b
  exact le_of_tendsto hS3_summ.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)

private lemma tendsto_riemann_sum {s : ℝ} (hs2 : 2 < s) (hs3 : s < 3) :
    Tendsto (fun x : ℝ => x * ∑' n : ℕ, g s (n * x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in Set.Ioi 0, g s u)) := by
  have hg_int : IntegrableOn (g s) (Set.Ioi 0) := g_integrableOn_Ioi hs2 hs3
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h_delta_lim : Tendsto (fun d : ℝ => d ^ (3 - s) / (3 - s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun d : ℝ => d ^ (3 - s) / (3 - s)) 0 :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 3 - s)).continuousAt.div_const _
    have h0 : (0 : ℝ) ^ (3 - s) / (3 - s) = 0 := by
      rw [Real.zero_rpow (by linarith), zero_div]
    have hc' : ContinuousWithinAt (fun d : ℝ => d ^ (3 - s) / (3 - s)) (Set.Ioi 0) 0 :=
      hc.continuousWithinAt
    simpa [ContinuousWithinAt, h0] using hc'
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_bound⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ ^ (3 - s) / (3 - s) < ε / 6 := by
    have hev := (Metric.tendsto_nhdsWithin_nhds.mp h_delta_lim) (ε / 6) (by linarith)
    rcases hev with ⟨r, hr_pos, hr⟩
    refine ⟨min (r / 2) (1 / 4), lt_min (by linarith only [hr_pos]) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    have hmem : min (r / 2) (1 / 4) ∈ Set.Ioi (0 : ℝ) :=
      Set.mem_Ioi.mpr (lt_min (by linarith only [hr_pos]) (by norm_num))
    have hdist : dist (min (r / 2) (1 / 4)) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hmem)]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_pos])
    have hr' := hr hmem hdist
    rw [Real.dist_eq, sub_zero] at hr'
    exact lt_of_le_of_lt (le_abs_self _) hr'
  have hs1_pos : 0 < s - 1 := by linarith
  have h_R_lim : Tendsto (fun R : ℝ => (R - 1) ^ (1 - s) / (s - 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun R : ℝ => (R - 1) ^ (s - 1)) atTop atTop :=
      (tendsto_rpow_atTop hs1_pos).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have hinv : Tendsto (fun R : ℝ => ((R - 1) ^ (s - 1))⁻¹ / (s - 1)) atTop (nhds 0) := by
      simpa using (hpow.inv_tendsto_atTop.div_const (s - 1))
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [← Real.rpow_neg (by linarith only [hR]), show -(s - 1) = 1 - s by ring]
  obtain ⟨R, hR2, hR_bound⟩ :
      ∃ R : ℝ, 2 < R ∧ (R - 1) ^ (1 - s) / (s - 1) < ε / 6 := by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h_R_lim) (ε / 6) (by linarith)
    refine ⟨max M 3, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
    have h := hM (max M 3) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hK_uc : UniformContinuousOn (g s) (Set.Icc (δ / 2) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((g_continuousOn s).mono fun u hu => Set.mem_Ioi.mpr (by linarith only [hδ_pos, hu.1]))
  let η : ℝ := ε / (6 * (R + 1))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hK_uc η hη_pos
  refine ⟨min ρ (min (δ / 2) (1 / 2)), lt_min hρ_pos (lt_min (by linarith) (by norm_num)), ?_⟩
  intro x hx_pos hx_dist
  rw [Set.mem_Ioi] at hx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  have hx_ρ : x < ρ := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hx_δ2 : x < δ / 2 := lt_of_lt_of_le hx_dist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx_half : x < 1 / 2 := lt_of_lt_of_le hx_dist (le_trans (min_le_right _ _) (min_le_right _ _))
  let N₁ : ℕ := Nat.ceil (δ / x)
  let N₂ : ℕ := Nat.ceil (R / x)
  have hN₁_pos : 1 ≤ N₁ := Nat.ceil_pos.mpr (div_pos hδ_pos hx_pos)
  have hN₁_ge : δ ≤ (N₁ : ℝ) * x := (div_le_iff₀ hx_pos).mp (Nat.le_ceil _)
  have hN₁_lt : ((N₁ - 1 : ℕ) : ℝ) * x < δ := by
    have hsub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := by rw [Nat.cast_sub hN₁_pos, Nat.cast_one]
    rw [hsub]
    have h2 : (N₁ : ℝ) - 1 < δ / x := by
      by_contra hcon
      push Not at hcon
      have hceil : N₁ ≤ N₁ - 1 := by
        rw [← Nat.cast_le (α := ℝ)]
        have := Nat.ceil_le.mpr (show δ / x ≤ ((N₁ - 1 : ℕ) : ℝ) by rwa [hsub])
        exact_mod_cast this
      omega
    exact (lt_div_iff₀ hx_pos).mp h2
  have hN₂_pos : 1 ≤ N₂ := Nat.ceil_pos.mpr (div_pos (by linarith only [hR2]) hx_pos)
  have hN₂_ge : R ≤ (N₂ : ℝ) * x := (div_le_iff₀ hx_pos).mp (Nat.le_ceil _)
  have hN₂_lt : ((N₂ - 1 : ℕ) : ℝ) * x < R := by
    have hsub : ((N₂ - 1 : ℕ) : ℝ) = (N₂ : ℝ) - 1 := by rw [Nat.cast_sub hN₂_pos, Nat.cast_one]
    rw [hsub]
    have h2 : (N₂ : ℝ) - 1 < R / x := by
      by_contra hcon
      push Not at hcon
      have hceil : N₂ ≤ N₂ - 1 := by
        rw [← Nat.cast_le (α := ℝ)]
        have := Nat.ceil_le.mpr (show R / x ≤ ((N₂ - 1 : ℕ) : ℝ) by rwa [hsub])
        exact_mod_cast this
      omega
    exact (lt_div_iff₀ hx_pos).mp h2
  have hN₁_lt_N₂ : N₁ < N₂ := by
    have h1 : (N₁ : ℝ) * x = ((N₁ - 1 : ℕ) : ℝ) * x + x := by
      rw [Nat.cast_sub hN₁_pos, Nat.cast_one]; ring
    have h2 : (N₁ : ℝ) * x < (N₂ : ℝ) * x := by linarith only [h1, hN₁_lt, hx_half, hδ_lt, hR2, hN₂_ge]
    exact_mod_cast lt_of_mul_lt_mul_right h2 hx_pos.le
  have hδ2_le_a : δ / 2 ≤ ((N₁ - 1 : ℕ) : ℝ) * x := by
    have h1 : (N₁ : ℝ) * x = ((N₁ - 1 : ℕ) : ℝ) * x + x := by
      rw [Nat.cast_sub hN₁_pos, Nat.cast_one]; ring
    linarith only [h1, hN₁_ge, hx_δ2]
  have hN₂_m1_ge : R - 1 < ((N₂ - 1 : ℕ) : ℝ) * x := by
    have h1 : (N₂ : ℝ) * x = ((N₂ - 1 : ℕ) : ℝ) * x + x := by
      rw [Nat.cast_sub hN₂_pos, Nat.cast_one]; ring
    linarith only [h1, hN₂_ge, hx_half]
  have hN₁_m1_lt_N₂_m1 : ((N₁ - 1 : ℕ) : ℝ) * x ≤ ((N₂ - 1 : ℕ) : ℝ) * x := by
    gcongr
  have hsumm_g : Summable (fun n : ℕ => g s ((n : ℝ) * x)) := by
    have hsumm_nat : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith only [hs2] : 1 < s)
      simpa [Real.rpow_neg] using h
    refine Summable.of_nonneg_of_le (fun n => g_nonneg s _) ?_ (hsumm_nat.mul_left (x ^ (-s)))
    intro n
    calc g s ((n : ℝ) * x) ≤ ((n : ℝ) * x) ^ (-s) := g_le_rpow_neg (mul_nonneg (Nat.cast_nonneg n) hx_pos.le)
      _ = x ^ (-s) * (n : ℝ) ^ (-s) := by
          rw [mul_comm, Real.mul_rpow hx_pos.le (Nat.cast_nonneg n)]
  let a : ℝ := ((N₁ - 1 : ℕ) : ℝ) * x
  let b : ℝ := ((N₂ - 1 : ℕ) : ℝ) * x
  have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hx_pos.le
  have hab : a ≤ b := hN₁_m1_lt_N₂_m1
  have hI1_int : IntegrableOn (g s) (Set.Ioc 0 a) := hg_int.mono_set fun u hu => hu.1
  have hI2_int : IntegrableOn (g s) (Set.Ioc a b) := hg_int.mono_set fun u hu => lt_of_le_of_lt ha_nonneg hu.1
  have hI3_int : IntegrableOn (g s) (Set.Ioi b) := hg_int.mono_set fun u hu => lt_of_le_of_lt (le_trans ha_nonneg hab) hu
  have hC_split : ∫ u in Set.Ioi 0, g s u =
      (∫ u in (0 : ℝ)..a, g s u) + (∫ u in a..b, g s u) + (∫ u in Set.Ioi b, g s u) := by
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; rcases le_or_gt u b with h' | h'; exact Or.inl ⟨h, h'⟩; exact Or.inr h'
      · rintro (⟨h, _⟩ | h); exact h; linarith only [ha_nonneg, hab, h]
    have hu2 : Set.Ioc (0 : ℝ) b = Set.Ioc 0 a ∪ Set.Ioc a b := by
      ext u; simp only [Set.mem_Ioc, Set.mem_union]
      constructor
      · intro h; rcases le_or_gt u a with h' | h'; exact Or.inl ⟨h.1, h'⟩; exact Or.inr ⟨h', h.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, le_trans h2 hab⟩; exact ⟨lt_of_le_of_lt ha_nonneg h1, h2⟩
    have hIb_int : IntegrableOn (g s) (Set.Ioc 0 b) := hg_int.mono_set fun u hu => hu.1
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIb_int hI3_int,
      hu2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc hI1_int hI2_int,
      intervalIntegral.integral_of_le ha_nonneg, intervalIntegral.integral_of_le hab]
  have hI1_nonneg : 0 ≤ ∫ u in (0 : ℝ)..a, g s u :=
    intervalIntegral.integral_nonneg ha_nonneg fun u _ => g_nonneg s u
  have hI1_le : ∫ u in (0 : ℝ)..a, g s u ≤ ε / 6 := by
    have hrpow_int : IntervalIntegrable (fun u : ℝ => u ^ (2 - s)) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith only [hs3])
    have hle1 : ∫ u in (0 : ℝ)..a, g s u ≤ ∫ u in (0 : ℝ)..a, u ^ (2 - s) := by
      rw [intervalIntegral.integral_of_le ha_nonneg, intervalIntegral.integral_of_le ha_nonneg]
      exact setIntegral_mono_on hI1_int hrpow_int.1 measurableSet_Ioc fun u hu => g_le_rpow_two_sub hu.1
    have hval : ∫ u in (0 : ℝ)..a, u ^ (2 - s) = a ^ (3 - s) / (3 - s) := by
      rw [integral_rpow (Or.inl (by linarith only [hs3])), Real.zero_rpow (by linarith only [hs3]),
        sub_zero, show (2 - s + 1 : ℝ) = 3 - s by ring]
    have hpow_le : a ^ (3 - s) / (3 - s) ≤ δ ^ (3 - s) / (3 - s) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ha_nonneg hN₁_lt.le (by linarith only [hs3])) (by linarith only [hs3])
    linarith only [hle1, hval, hpow_le, hδ_bound]
  have hI3_nonneg : 0 ≤ ∫ u in Set.Ioi b, g s u :=
    setIntegral_nonneg measurableSet_Ioi fun u _ => g_nonneg s u
  have hI3_le : ∫ u in Set.Ioi b, g s u ≤ ε / 6 := by
    have hb_pos : 0 < b := by linarith only [hR2, hN₂_m1_ge]
    have hrpow_int : IntegrableOn (fun u : ℝ => u ^ (-s)) (Set.Ioi b) :=
      integrableOn_Ioi_rpow_of_lt (by linarith only [hs2]) hb_pos
    have hle1 : ∫ u in Set.Ioi b, g s u ≤ ∫ u in Set.Ioi b, u ^ (-s) :=
      setIntegral_mono_on hI3_int hrpow_int measurableSet_Ioi fun u hu =>
        g_le_rpow_neg (by linarith only [hb_pos, Set.mem_Ioi.mp hu])
    have hval : ∫ u in Set.Ioi b, u ^ (-s) = b ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith only [hs2]) hb_pos, show -s + 1 = 1 - s by ring]
      have hs1_ne : s - 1 ≠ 0 := by linarith only [hs2]
      have hs1_ne' : 1 - s ≠ 0 := by linarith only [hs2]
      field_simp
      ring
    have hpow_le : b ^ (1 - s) / (s - 1) ≤ (R - 1) ^ (1 - s) / (s - 1) :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by linarith only [hR2]) hN₂_m1_ge.le (by linarith only [hs2]))
        (by linarith only [hs2])
    linarith only [hle1, hval, hpow_le, hR_bound]
  have hsum_split := hsumm_g.sum_add_tsum_nat_add N₂
  have hS_eq : x * ∑' n : ℕ, g s ((n : ℝ) * x) =
      (∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x)) +
      (∑ n ∈ Finset.Ico N₁ N₂, x * g s ((n : ℝ) * x)) +
      (∑' k : ℕ, x * g s (((k + N₂ : ℕ) : ℝ) * x)) := by
    have hrng : ∑ n ∈ Finset.range N₂, g s ((n : ℝ) * x) =
        (∑ n ∈ Finset.range N₁, g s ((n : ℝ) * x)) + (∑ n ∈ Finset.Ico N₁ N₂, g s ((n : ℝ) * x)) :=
      (Finset.sum_range_add_sum_Ico _ hN₁_lt_N₂.le).symm
    rw [← hsum_split, hrng, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, ← tsum_mul_left]
  have hS1_nonneg : 0 ≤ ∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x) :=
    Finset.sum_nonneg fun n _ => mul_nonneg hx_pos.le (g_nonneg s _)
  have hS1_le : ∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x) ≤ ε / 6 :=
    (S1_bound hs2 hs3 hx_pos N₁ hN₁_pos hN₁_lt).trans hδ_bound.le
  have hS2_diff : |∑ n ∈ Finset.Ico N₁ N₂, x * g s ((n : ℝ) * x) - ∫ u in a..b, g s u| ≤ ε / 6 := by
    have h1 := S2_diff_bound hx_pos hx_ρ hρ hη_pos N₁ N₂ hN₁_pos hN₂_pos hN₁_lt_N₂
      hδ2_le_a (by linarith only [hN₂_lt]) hδ_pos
    have h2 : η * (b - a) ≤ η * (R + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha_nonneg, hN₂_lt]) hη_pos.le
    have h3 : η * (R + 1) = ε / 6 := by dsimp [η]; field_simp [show R + 1 ≠ 0 by linarith only [hR2]]
    exact h1.trans (h2.trans_eq h3)
  have hS3_nonneg : 0 ≤ ∑' k : ℕ, x * g s (((k + N₂ : ℕ) : ℝ) * x) :=
    tsum_nonneg fun k => mul_nonneg hx_pos.le (g_nonneg s _)
  have hS3_le : ∑' k : ℕ, x * g s (((k + N₂ : ℕ) : ℝ) * x) ≤ ε / 6 :=
    (S3_bound hs2 hx_pos hsumm_g N₂ hN₂_pos hR2 hN₂_m1_ge).trans hR_bound.le
  rw [Real.dist_eq, hS_eq, hC_split]
  set S1 := ∑ n ∈ Finset.range N₁, x * g s ((n : ℝ) * x)
  set S2 := ∑ n ∈ Finset.Ico N₁ N₂, x * g s ((n : ℝ) * x)
  set S3 := ∑' k : ℕ, x * g s (((k + N₂ : ℕ) : ℝ) * x)
  set I1 := ∫ u in (0 : ℝ)..a, g s u
  set I2 := ∫ u in a..b, g s u
  set I3 := ∫ u in Set.Ioi b, g s u
  have hS1_abs : |S1 - I1| ≤ ε / 6 := abs_sub_le_iff.mpr ⟨by linarith only [hS1_le, hI1_nonneg], by linarith only [hI1_le, hS1_nonneg]⟩
  have hS3_abs : |S3 - I3| ≤ ε / 6 := abs_sub_le_iff.mpr ⟨by linarith only [hS3_le, hI3_nonneg], by linarith only [hI3_le, hS3_nonneg]⟩
  calc |S1 + S2 + S3 - (I1 + I2 + I3)|
      = |(S1 - I1) + (S2 - I2) + (S3 - I3)| := by ring_nf
    _ ≤ |S1 - I1| + |S2 - I2| + |S3 - I3| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε / 6 + ε / 6 + ε / 6 := add_le_add (add_le_add hS1_abs hS2_diff) hS3_abs
    _ < ε := by linarith only [hε]

end OMA.S_mo_125813.Proof

theorem OMA.solution : type_of% @OMA.S_mo_125813.main := by
  intro α hα1 hα2
  let s : ℝ := 1 + α
  have hs2 : 2 < s := by dsimp [s]; linarith
  have hs3 : s < 3 := by dsimp [s]; linarith
  let θ : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-s)
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro n
    dsimp [θ]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · intro x
    have hsumm_nat : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s)
      simpa [Real.rpow_neg] using h
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsumm_nat
    · refine mul_nonneg ?_ (sq_nonneg _)
      dsimp [θ]; split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hθ_le : θ n ≤ (n : ℝ) ^ (-s) := by
        dsimp [θ]; split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
        · exact le_rfl
      have hθ_nn : 0 ≤ θ n := by
        dsimp [θ]; split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      calc θ n * Real.sin ((n : ℝ) * x) ^ 2
          ≤ θ n * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) hθ_nn
        _ = θ n := mul_one _
        _ ≤ (n : ℝ) ^ (-s) := hθ_le
  · refine ⟨∫ u in Set.Ioi 0, OMA.S_mo_125813.Proof.g s u,
      (OMA.S_mo_125813.Proof.g_integral_pos hs2 hs3).ne', ?_⟩
    have hlim := OMA.S_mo_125813.Proof.tendsto_riemann_sum hs2 hs3
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi] at hx
    have hterm : (fun n : ℕ => θ n * Real.sin ((n : ℝ) * x) ^ 2) =
        (fun n : ℕ => x ^ α * (x * OMA.S_mo_125813.Proof.g s (n * x))) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [θ, OMA.S_mo_125813.Proof.g]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx
        simp only [θ, if_neg hn0, OMA.S_mo_125813.Proof.g, if_pos hnx_pos]
        rw [Real.mul_rpow hn_pos.le hx.le]
        have hxpow : x ^ α * x ^ (1 : ℝ) * x ^ (-s) = 1 := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          have : α + 1 + -s = 0 := by dsimp [s]; ring
          rw [this, Real.rpow_zero]
        calc (n : ℝ) ^ (-s) * Real.sin ((n : ℝ) * x) ^ 2
            = (n : ℝ) ^ (-s) * (x ^ α * x ^ (1 : ℝ) * x ^ (-s)) * Real.sin ((n : ℝ) * x) ^ 2 := by
              rw [hxpow, mul_one]
          _ = x ^ α * (x * ((n : ℝ) ^ (-s) * x ^ (-s) * Real.sin ((n : ℝ) * x) ^ 2)) := by
              rw [Real.rpow_one]; ring
    rw [hterm, tsum_mul_left, tsum_mul_left, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx α).ne']
