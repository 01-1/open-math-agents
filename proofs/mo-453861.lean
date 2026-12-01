import OMAStatements.S_mo_453861

open MeasureTheory Filter Set Real
open scoped Topology Interval

private noncomputable def hFun (u : ℝ) : ℝ := ((1 + u) ^ 2)⁻¹ * Real.sin u

private lemma hFun_cont_zero : ∀ a b : ℝ, 0 ≤ a → ContinuousOn hFun (Set.Icc a b) := by
  intro a b ha
  refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
  refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 2) ?_
  intro u hu
  have hu0 : 0 ≤ u := ha.trans hu.1
  positivity

private lemma hFun_ii {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable hFun volume a b :=
  (hFun_cont_zero a b ha).intervalIntegrable_of_Icc hab

private lemma hFun_period_nonneg (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ ∫ t in (0 : ℝ)..(2 * π), ((1 + (a + t)) ^ 2)⁻¹ * Real.sin t := by
  have hint : ∀ c d : ℝ, 0 ≤ c → c ≤ d →
      IntervalIntegrable (fun t => ((1 + (a + t)) ^ 2)⁻¹ * Real.sin t) volume c d := by
    intro c d hc hcd
    refine ContinuousOn.intervalIntegrable_of_Icc hcd ?_
    refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
    refine ContinuousOn.inv₀ ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).pow 2) ?_
    intro t ht
    have ht0 : 0 ≤ t := hc.trans ht.1
    positivity
  have h01 := hint 0 π le_rfl Real.pi_pos.le
  have h12 := hint π (2 * π) Real.pi_pos.le (by linarith [Real.pi_pos])
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  have hshift :
      ∫ t in π..(2 * π), ((1 + (a + t)) ^ 2)⁻¹ * Real.sin t =
        -∫ t in (0 : ℝ)..π, ((1 + (a + (t + π))) ^ 2)⁻¹ * Real.sin t := by
    have h := intervalIntegral.integral_comp_add_right
      (fun t => ((1 + (a + t)) ^ 2)⁻¹ * Real.sin t) π (a := (0 : ℝ)) (b := π)
    have h2 : (0 : ℝ) + π = π := zero_add π
    have h3 : π + π = 2 * π := by ring
    rw [h2, h3] at h
    rw [← h]
    simp_rw [Real.sin_add_pi, mul_neg, intervalIntegral.integral_neg]
  rw [hshift, ← sub_eq_add_neg, ← intervalIntegral.integral_sub h01]
  · refine intervalIntegral.integral_nonneg Real.pi_pos.le fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht.2
    have hle : ((1 + (a + (t + π))) ^ 2)⁻¹ ≤ ((1 + (a + t)) ^ 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hpi : 0 ≤ π := Real.pi_pos.le
      nlinarith
    have hsub : 0 ≤ ((1 + (a + t)) ^ 2)⁻¹ - ((1 + (a + (t + π))) ^ 2)⁻¹ := sub_nonneg.mpr hle
    calc
      0 ≤ (((1 + (a + t)) ^ 2)⁻¹ - ((1 + (a + (t + π))) ^ 2)⁻¹) * Real.sin t :=
        mul_nonneg hsub hsin
      _ = ((1 + (a + t)) ^ 2)⁻¹ * Real.sin t - ((1 + (a + (t + π))) ^ 2)⁻¹ * Real.sin t := by
        ring
  · refine ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le ?_
    refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
    refine ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.add (continuousOn_id.add continuousOn_const))).pow 2) ?_
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hpi : 0 ≤ π := Real.pi_pos.le
    positivity

private lemma hFun_partial_period_nonneg (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * π) :
    0 ≤ ∫ u in ((k : ℝ) * (2 * π))..((k : ℝ) * (2 * π) + r), hFun u := by
  have ha : 0 ≤ (k : ℝ) * (2 * π) := by positivity
  have hc : ∀ u, hFun ((k : ℝ) * (2 * π) + u) =
      ((1 + ((k : ℝ) * (2 * π) + u)) ^ 2)⁻¹ * Real.sin u := by
    intro u
    unfold hFun
    rw [add_comm ((k : ℝ) * (2 * π)) u, Real.sin_periodic.nat_mul k u]
  have hcomp : ∫ u in ((k : ℝ) * (2 * π))..((k : ℝ) * (2 * π) + r), hFun u =
      ∫ t in (0 : ℝ)..r, ((1 + ((k : ℝ) * (2 * π) + t)) ^ 2)⁻¹ * Real.sin t := by
    have h := intervalIntegral.integral_comp_add_left hFun ((k : ℝ) * (2 * π)) (a := (0 : ℝ)) (b := r)
    rw [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact hc t
  rw [hcomp]
  rcases le_or_gt r π with hrπ | hrπ
  · refine intervalIntegral.integral_nonneg hr0 fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    refine mul_nonneg (by positivity) ?_
    exact Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht.2.trans hrπ)
  · have hint0r : IntervalIntegrable (fun t => ((1 + ((k : ℝ) * (2 * π) + t)) ^ 2)⁻¹ * Real.sin t)
        volume 0 r := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr0 ?_
      refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
      refine ContinuousOn.inv₀
        ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).pow 2) ?_
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      positivity
    have hintr2 : IntervalIntegrable (fun t => ((1 + ((k : ℝ) * (2 * π) + t)) ^ 2)⁻¹ * Real.sin t)
        volume r (2 * π) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr2 ?_
      refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
      refine ContinuousOn.inv₀
        ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).pow 2) ?_
      intro t ht
      have ht0 : 0 ≤ t := hr0.trans ht.1
      positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0r hintr2
    have hneg : 0 ≤ -∫ t in r..(2 * π), ((1 + ((k : ℝ) * (2 * π) + t)) ^ 2)⁻¹ * Real.sin t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hr2 fun t ht => ?_
      have ht0 : 0 ≤ t := hr0.trans ht.1
      have hsin : Real.sin t ≤ 0 := by
        have ht' : t - π ∈ Set.Icc 0 π := ⟨by linarith [ht.1, hrπ], by linarith [ht.2]⟩
        have hs : 0 ≤ Real.sin (t - π) := Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2
        have heq : Real.sin t = -Real.sin (t - π) := by
          have := Real.sin_add_pi (t - π)
          simp [sub_add_cancel] at this ⊢
        linarith
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin)
    linarith [hFun_period_nonneg ((k : ℝ) * (2 * π)) ha]

private lemma hFun_tail_two_pi_nonneg :
    ∀ m : ℕ, ∀ B : ℝ, 2 * π ≤ B → B ≤ ((m + 2 : ℕ) : ℝ) * (2 * π) →
      0 ≤ ∫ u in (2 * π)..B, hFun u := by
  intro m
  induction m with
  | zero =>
    intro B hB0 hB1
    have h1 := hFun_partial_period_nonneg 1 (B - 2 * π) (by linarith) (by push_cast at hB1 ⊢; linarith)
    simpa [one_mul, add_sub_cancel] using h1
  | succ m ih =>
    intro B hB0 hB1
    rcases le_or_gt B (((m + 2 : ℕ) : ℝ) * (2 * π)) with hle | hgt
    · exact ih B hB0 hle
    · have hB_ge : ((m + 2 : ℕ) : ℝ) * (2 * π) ≤ B := hgt.le
      have ha : 0 ≤ ((m + 2 : ℕ) : ℝ) * (2 * π) := by positivity
      have hmid_ge : 2 * π ≤ ((m + 2 : ℕ) : ℝ) * (2 * π) := by
        have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        nlinarith [Real.pi_pos]
      have hint1 := hFun_ii (by positivity) hmid_ge
      have hint2 := hFun_ii ha hB_ge
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 := ih (((m + 2 : ℕ) : ℝ) * (2 * π)) hmid_ge le_rfl
      have h2 := hFun_partial_period_nonneg (m + 2) (B - ((m + 2 : ℕ) : ℝ) * (2 * π))
        (by linarith) (by push_cast at hB1 ⊢; linarith)
      have heq : ((m + 2 : ℕ) : ℝ) * (2 * π) + (B - ((m + 2 : ℕ) : ℝ) * (2 * π)) = B := by ring
      rw [heq] at h2
      linarith

private lemma hFun_pi_two_pi_ge :
    -(1 / 8 : ℝ) ≤ ∫ u in π..(2 * π), hFun u := by
  have hint_pi2 : IntervalIntegrable hFun volume π (2 * π) :=
    hFun_ii Real.pi_pos.le (by linarith [Real.pi_pos])
  have hint_bd : IntervalIntegrable (fun u : ℝ => ((1 + π) ^ 2)⁻¹ * Real.sin u) volume π (2 * π) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hmono : ∫ u in π..(2 * π), ((1 + π) ^ 2)⁻¹ * Real.sin u ≤ ∫ u in π..(2 * π), hFun u := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_bd hint_pi2 fun u hu => ?_
    have hsin : Real.sin u ≤ 0 := by
      have hs : 0 ≤ Real.sin (u - π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])
      have heq : Real.sin u = -Real.sin (u - π) := by
        have := Real.sin_add_pi (u - π)
        simp [sub_add_cancel] at this ⊢
      linarith
    have hle : ((1 + u) ^ 2)⁻¹ ≤ ((1 + π) ^ 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hpi : 0 ≤ π := Real.pi_pos.le
      nlinarith [hu.1]
    exact mul_le_mul_of_nonpos_right hle hsin
  have hsin_int : ∫ u in π..(2 * π), Real.sin u = -2 := by
    have hd : ∀ u ∈ [[π, 2 * π]], HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin u) u :=
      fun u _ => (Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Real.continuous_sin.intervalIntegrable _ _)
    rw [Real.cos_two_pi, Real.cos_pi] at h
    linarith
  have hval : ∫ u in π..(2 * π), ((1 + π) ^ 2)⁻¹ * Real.sin u = -2 * ((1 + π) ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_const_mul, hsin_int]
    ring
  have hpi3 : 3 < π := Real.pi_gt_three
  have hinv : ((1 + π) ^ 2)⁻¹ ≤ 1 / 16 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

private lemma hFun_ge_of_ge_pi (A : ℝ) (hA : π ≤ A) : 1 / 40 ≤ ∫ u in (0 : ℝ)..A, hFun u := by
  have hint_0pi := hFun_ii le_rfl Real.pi_pos.le
  have h0pi_ge : 11 / 70 ≤ ∫ u in (0 : ℝ)..π, hFun u := by
    have ha : 0 ≤ π / 6 := by positivity
    have hab : π / 6 ≤ 5 * π / 6 := by linarith [Real.pi_pos]
    have hb : 5 * π / 6 ≤ π := by linarith [Real.pi_pos]
    have hint1 := hFun_ii le_rfl ha
    have hint2 := hFun_ii ha hab
    have hint3 := hFun_ii (by positivity : 0 ≤ 5 * π / 6) hb
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    rw [← hsplit1] at hsplit2
    have hn1 : 0 ≤ ∫ u in (0 : ℝ)..(π / 6), hFun u := by
      refine intervalIntegral.integral_nonneg ha fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [hu.2, Real.pi_pos]))
    have hn3 : 0 ≤ ∫ u in (5 * π / 6)..π, hFun u := by
      refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun u hu => ?_
      have hu0 : 0 ≤ u := by linarith [hu.1, Real.pi_pos]
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu.2)
    have hmid : 11 / 70 ≤ ∫ u in (π / 6)..(5 * π / 6), hFun u := by
      have hsin_ge : ∀ u ∈ Set.Icc (π / 6) (5 * π / 6), 1 / 2 ≤ Real.sin u := by
        intro u hu
        rcases le_or_gt u (π / 2) with hu2 | hu2
        · have := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, hu.1], hu2⟩ hu.1
          simpa [Real.sin_pi_div_six] using this
        · have hpu1 : π / 6 ≤ π - u := by linarith [hu.2]
          have hpu2 : π - u ≤ π / 2 := by linarith [hu2]
          have := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, hpu1], hpu2⟩ hpu1
          simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using this
      have hint_inv : IntervalIntegrable (fun u : ℝ => ((1 + u) ^ 2)⁻¹ * (1 / 2)) volume (π / 6) (5 * π / 6) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
        refine ContinuousOn.mul ?_ continuousOn_const
        refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 2) ?_
        intro u hu
        have hu0 : 0 ≤ u := ha.trans hu.1
        positivity
      have hmono : ∫ u in (π / 6)..(5 * π / 6), ((1 + u) ^ 2)⁻¹ * (1 / 2) ≤
          ∫ u in (π / 6)..(5 * π / 6), hFun u := by
        refine intervalIntegral.integral_mono_on hab hint_inv hint2 fun u hu => ?_
        have hu0 : 0 ≤ u := ha.trans hu.1
        exact mul_le_mul_of_nonneg_left (hsin_ge u hu) (by positivity)
      have hftc : ∫ u in (π / 6)..(5 * π / 6), ((1 + u) ^ 2)⁻¹ =
          (1 + π / 6)⁻¹ - (1 + 5 * π / 6)⁻¹ := by
        have hd : ∀ u ∈ [[π / 6, 5 * π / 6]], HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) (((1 + u) ^ 2)⁻¹) u := by
          intro u hu
          rw [uIcc_of_le hab] at hu
          have hpos : 1 + u ≠ 0 := by linarith [ha.trans hu.1]
          have h1 := ((hasDerivAt_id u).const_add 1).inv hpos
          exact h1.neg.congr_deriv (by dsimp; ring)
        have hi : IntervalIntegrable (fun u : ℝ => ((1 + u) ^ 2)⁻¹) volume (π / 6) (5 * π / 6) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
          refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 2) ?_
          intro u hu
          have hu0 : 0 ≤ u := ha.trans hu.1
          positivity
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
        linarith
      have hmul : ∫ u in (π / 6)..(5 * π / 6), ((1 + u) ^ 2)⁻¹ * (1 / 2) =
          ((1 + π / 6)⁻¹ - (1 + 5 * π / 6)⁻¹) * (1 / 2) := by
        rw [intervalIntegral.integral_mul_const, hftc]
      have hpi3 : 3 < π := Real.pi_gt_three
      have hpi4 : π < 4 := Real.pi_lt_four
      have hb1 : (3 / 5 : ℝ) < (1 + π / 6)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by linarith)]
        linarith
      have hb2 : (1 + 5 * π / 6)⁻¹ < 2 / 7 := by
        rw [← one_div, div_lt_iff₀ (by linarith)]
        linarith
      linarith
    linarith
  have hpiA_ge : -(1 / 8 : ℝ) ≤ ∫ u in π..A, hFun u := by
    rcases le_or_gt A (2 * π) with hA2 | hA2
    · have hint_piA := hFun_ii Real.pi_pos.le hA
      have hint_A2 := hFun_ii (Real.pi_pos.le.trans hA) hA2
      have h2pi := intervalIntegral.integral_add_adjacent_intervals hint_piA hint_A2
      have hnonpos : 0 ≤ -∫ u in A..(2 * π), hFun u := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hA2 fun u hu => ?_
        have hu0 : 0 ≤ u := by linarith [Real.pi_pos, hA, hu.1]
        have hs : 0 ≤ Real.sin (u - π) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hA, hu.1]) (by linarith [hu.2])
        have heq : Real.sin u = -Real.sin (u - π) := by
          have := Real.sin_add_pi (u - π)
          simp [sub_add_cancel] at this ⊢
        have hsin : Real.sin u ≤ 0 := by linarith
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin)
      linarith [hFun_pi_two_pi_ge]
    · have hint_pi2 : IntervalIntegrable hFun volume π (2 * π) :=
        hFun_ii Real.pi_pos.le (by linarith [Real.pi_pos])
      have hint_2A := hFun_ii (by positivity) hA2.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_pi2 hint_2A]
      set m := ⌊A / (2 * π)⌋₊
      have hm_lt : A / (2 * π) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_le : A ≤ ((m + 2 : ℕ) : ℝ) * (2 * π) := by
        have h2pi : 0 < 2 * π := by positivity
        have hmul : A < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hm_lt
        push_cast
        linarith [Real.pi_pos]
      have h2A_nonneg := hFun_tail_two_pi_nonneg m A hA2.le hm_le
      linarith [hFun_pi_two_pi_ge]
  have hint_piA := hFun_ii Real.pi_pos.le hA
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0pi hint_piA]
  linarith

private lemma hFun_nonneg (A : ℝ) (hA : 0 ≤ A) : 0 ≤ ∫ u in (0 : ℝ)..A, hFun u := by
  rcases le_or_gt A π with hle | hgt
  · refine intervalIntegral.integral_nonneg hA fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hu.2.trans hle))
  · linarith [hFun_ge_of_ge_pi A hgt.le]

private lemma hFun_ge_half (A : ℝ) (hA : 1 / 2 ≤ A) : 1 / 72 ≤ ∫ u in (0 : ℝ)..A, hFun u := by
  rcases le_or_gt A π with hle | hgt
  · have ha : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hab : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    have hint1 := hFun_ii le_rfl ha
    have hint2 := hFun_ii ha hab
    have hint3 := hFun_ii (by norm_num : (0 : ℝ) ≤ 1 / 2) hA
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    rw [← hsplit1] at hsplit2
    have hn1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4), hFun u := by
      refine intervalIntegral.integral_nonneg ha fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [hu.2, Real.pi_gt_three]))
    have hn3 : 0 ≤ ∫ u in (1 / 2)..A, hFun u := by
      refine intervalIntegral.integral_nonneg hA fun u hu => ?_
      have hu0 : 0 ≤ u := by linarith [hu.1]
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hu.2.trans hle))
    have hmid : 1 / 72 ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2), hFun u := by
      have hc : ∫ u in (1 / 4 : ℝ)..(1 / 2), (1 / 18 : ℝ) = 1 / 72 := by norm_num
      rw [← hc]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint2 ?_
      intro u hu
      have hu2 : u ≤ π / 2 := by linarith [hu.2, Real.pi_gt_three]
      have hsin : 1 / 8 ≤ Real.sin u := by
        have hj := Real.mul_le_sin (by linarith [hu.1]) hu2
        have hpi4 : π < 4 := Real.pi_lt_four
        have : (1 / 8 : ℝ) ≤ 2 / π * u := by
          have : (2 / 4 : ℝ) * (1 / 4) ≤ 2 / π * u := by
            gcongr
            exact hu.1
          linarith
        exact this.trans hj
      have hinv : (4 / 9 : ℝ) ≤ ((1 + u) ^ 2)⁻¹ := by
        have hu0 : 0 ≤ u := by linarith [hu.1]
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [hu.1, hu.2]
      dsimp [hFun]
      nlinarith
    linarith
  · linarith [hFun_ge_of_ge_pi A hgt.le]

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨1 / 72, by norm_num, fun l hl => ?_⟩
  refine ⟨fun _ => 1, measurable_const, fun _ => norm_one.le, ?_⟩
  have hl0 : l ≠ 0 := by linarith
  have hlpos : 0 < l := by linarith
  have hK_cont : ∀ x : ℝ, Continuous (fun y : ℝ => OMA.S_mo_453861.K l x y) := by
    intro x
    unfold OMA.S_mo_453861.K
    refine Continuous.mul ?_ (Complex.continuous_exp.comp ?_)
    · refine Continuous.inv₀ ?_ ?_
      · exact Complex.continuous_ofReal.comp
          (((continuous_const.add (continuous_const.mul
            (continuous_abs.comp (continuous_const.sub continuous_id)))).pow 2))
      · intro y
        rw [Ne, Complex.ofReal_eq_zero]
        have : 0 ≤ |x - y| := abs_nonneg _
        positivity
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id)))).mul
        continuous_const
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (1 / 72 : ℝ) / l ≤ ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ := by
    intro x hx
    have him_le : Complex.im (∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1) ≤
        ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ :=
      (Complex.abs_im_le_norm _).trans' (le_abs_self _)
    refine le_trans ?_ him_le
    have hint_K : IntervalIntegrable (fun y => OMA.S_mo_453861.K l x y * 1) volume 0 1 :=
      ((hK_cont x).mul continuous_const).intervalIntegrable 0 1
    have him_eq : Complex.im (∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1) =
        ∫ y in (0 : ℝ)..1, Complex.im (OMA.S_mo_453861.K l x y * 1) := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hint_K).symm
    rw [him_eq]
    have him_pt : ∀ y, Complex.im (OMA.S_mo_453861.K l x y * 1) = hFun (l * |x - y|) := by
      intro y
      unfold OMA.S_mo_453861.K hFun
      simp only [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_inv, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im, Complex.add_im,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      ring
    simp_rw [him_pt]
    have hcont_hy : Continuous (fun y : ℝ => hFun (l * |x - y|)) := by
      unfold hFun
      refine Continuous.mul (Continuous.inv₀ ?_ ?_) (Real.continuous_sin.comp ?_)
      · exact (continuous_const.add (continuous_const.mul
          (continuous_abs.comp (continuous_const.sub continuous_id)))).pow 2
      · intro y
        have : 0 ≤ |x - y| := abs_nonneg _
        positivity
      · exact continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))
    have hint_left : IntervalIntegrable (fun y => hFun (l * |x - y|)) volume 0 x :=
      hcont_hy.intervalIntegrable 0 x
    have hint_right : IntervalIntegrable (fun y => hFun (l * |x - y|)) volume x 1 :=
      hcont_hy.intervalIntegrable x 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hL : ∫ y in (0 : ℝ)..x, hFun (l * |x - y|) =
        l⁻¹ * ∫ u in (0 : ℝ)..(l * x), hFun u := by
      have hcongr : ∫ y in (0 : ℝ)..x, hFun (l * |x - y|) =
          ∫ y in (0 : ℝ)..x, hFun (l * (x - y)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.1] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_sub_left (fun z => hFun (l * z)) x
        (a := (0 : ℝ)) (b := x)
      rw [sub_self, sub_zero] at hsub
      rw [hsub, intervalIntegral.integral_comp_mul_left hFun hl0, mul_zero, smul_eq_mul]
    have hR : ∫ y in x..1, hFun (l * |x - y|) =
        l⁻¹ * ∫ u in (0 : ℝ)..(l * (1 - x)), hFun u := by
      have hcongr : ∫ y in x..1, hFun (l * |x - y|) =
          ∫ y in x..1, hFun (l * (y - x)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.2] at hy
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_sub_right (fun z => hFun (l * z)) x
        (a := x) (b := (1 : ℝ))
      rw [sub_self] at hsub
      rw [hsub, intervalIntegral.integral_comp_mul_left hFun hl0, mul_zero, smul_eq_mul]
    rw [hL, hR, ← mul_add]
    have hsum : 1 / 72 ≤ (∫ u in (0 : ℝ)..(l * x), hFun u) +
        ∫ u in (0 : ℝ)..(l * (1 - x)), hFun u := by
      have h0A1 := hFun_nonneg (l * x) (mul_nonneg hlpos.le hx.1)
      have h0A2 := hFun_nonneg (l * (1 - x)) (mul_nonneg hlpos.le (sub_nonneg.mpr hx.2))
      rcases le_or_gt (1 / 2 : ℝ) (l * x) with h1 | h1
      · linarith [hFun_ge_half (l * x) h1]
      · have h2 : 1 / 2 ≤ l * (1 - x) := by nlinarith
        linarith [hFun_ge_half (l * (1 - x)) h2]
    calc
      (1 / 72 : ℝ) / l = l⁻¹ * (1 / 72) := by ring
      _ ≤ l⁻¹ * ((∫ u in (0 : ℝ)..(l * x), hFun u) + ∫ u in (0 : ℝ)..(l * (1 - x)), hFun u) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hlpos.le)
  have hK_uncurry : Continuous (Function.uncurry (fun x y : ℝ => OMA.S_mo_453861.K l x y * 1)) := by
    unfold Function.uncurry OMA.S_mo_453861.K
    refine Continuous.mul ?_ continuous_const
    refine Continuous.mul (Continuous.inv₀ ?_ ?_) (Complex.continuous_exp.comp ?_)
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_const.mul
          (continuous_abs.comp (continuous_fst.sub continuous_snd)))).pow 2)
    · intro p
      rw [Ne, Complex.ofReal_eq_zero]
      have : 0 ≤ |p.1 - p.2| := abs_nonneg _
      positivity
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))).mul
        continuous_const
  have hcont_norm : Continuous (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hK_uncurry continuous_const).norm
  have hc_int : ∫ x in (0 : ℝ)..1, (1 / 72 : ℝ) / l = (1 / 72 : ℝ) / l := by simp
  rw [← hc_int]
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (hcont_norm.intervalIntegrable 0 1) hpoint
