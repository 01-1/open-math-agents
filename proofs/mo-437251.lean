import OMAStatements.S_mo_437251
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory

namespace OMA.P_mo_437251

section Helpers

private lemma abs_sq_le_mul_sqrt {T s u : ℝ} (hs : s ∈ Set.Icc 0 T) (hu : u ∈ Set.Icc 0 T) :
    |s - u| ≤ Real.sqrt T * Real.sqrt |s - u| := by
  have hsu : |s - u| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
  calc
    |s - u| = Real.sqrt |s - u| * Real.sqrt |s - u| := (Real.mul_self_sqrt (abs_nonneg _)).symm
    _ ≤ Real.sqrt T * Real.sqrt |s - u| := by gcongr

private lemma lipschitzWith_mul_unit {f₁ f₂ : ℝ → ℝ} {L₁ L₂ : NNReal}
    (hf₁ : LipschitzWith L₁ f₁) (hf₂ : LipschitzWith L₂ f₂)
    (hb₁ : ∀ x : ℝ, |f₁ x| ≤ 1) (hb₂ : ∀ x : ℝ, |f₂ x| ≤ 1) :
    LipschitzWith (L₁ + L₂) (fun x => f₁ x * f₂ x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hd1 : |f₁ x - f₁ y| ≤ (L₁ : ℝ) * |x - y| := by
    have h := hf₁.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at h
  have hd2 : |f₂ x - f₂ y| ≤ (L₂ : ℝ) * |x - y| := by
    have h := hf₂.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at h
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |f₁ x * f₂ x - f₁ y * f₂ y| = |(f₁ x - f₁ y) * f₂ x + f₁ y * (f₂ x - f₂ y)| := by
    ring_nf
  rw [h1]
  calc
    |(f₁ x - f₁ y) * f₂ x + f₁ y * (f₂ x - f₂ y)|
      ≤ |(f₁ x - f₁ y) * f₂ x| + |f₁ y * (f₂ x - f₂ y)| := abs_add_le _ _
    _ = |f₁ x - f₁ y| * |f₂ x| + |f₁ y| * |f₂ x - f₂ y| := by rw [abs_mul, abs_mul]
    _ ≤ |f₁ x - f₁ y| * 1 + 1 * |f₂ x - f₂ y| := by
      gcongr
      · exact hb₂ x
      · exact hb₁ y
    _ = |f₁ x - f₁ y| + |f₂ x - f₂ y| := by ring
    _ ≤ (L₁ : ℝ) * |x - y| + (L₂ : ℝ) * |x - y| := add_le_add hd1 hd2
    _ = ((L₁ + L₂ : NNReal) : ℝ) * |x - y| := by push_cast; ring

private lemma lipschitzWith_prod_unit {N : ℕ} (g : Fin N → ℝ → ℝ) (L : NNReal)
    (hgL : ∀ m : Fin N, LipschitzWith L (g m))
    (hgb : ∀ m : Fin N, ∀ x : ℝ, |g m x| ≤ 1) :
    LipschitzWith (N • L) (fun x => ∏ m : Fin N, g m x) := by
  induction N with
  | zero =>
    simp only [zero_smul]
    exact LipschitzWith.const (1 : ℝ)
  | succ N ih =>
    have hgL' : ∀ m : Fin N, LipschitzWith L (fun x => g m.castSucc x) := fun m => hgL m.castSucc
    have hgb' : ∀ m : Fin N, ∀ x : ℝ, |g m.castSucc x| ≤ 1 := fun m x => hgb m.castSucc x
    have hprev := ih (fun m => g m.castSucc) hgL' hgb'
    have hprevb : ∀ x : ℝ, |∏ m : Fin N, g m.castSucc x| ≤ 1 := by
      intro x
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun m _ => hgb' m x)
    have hlast := hgL (Fin.last N)
    have hcomb := lipschitzWith_mul_unit hprev hlast hprevb (fun x => hgb (Fin.last N) x)
    have hcast : (N • L + L : NNReal) = (N + 1) • L := by
      rw [succ_nsmul]
    rw [hcast] at hcomb
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact hcomb.dist_le_mul x y

private lemma one_sub_prod_le_sum {N : ℕ} (a : Fin N → ℝ)
    (ha0 : ∀ m : Fin N, 0 ≤ a m) (ha1 : ∀ m : Fin N, a m ≤ 1) :
    1 - ∏ m : Fin N, a m ≤ ∑ m : Fin N, (1 - a m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hprod1 : ∏ m : Fin N, a m.castSucc ≤ 1 :=
      Finset.prod_le_one (fun m _ => ha0 m.castSucc) (fun m _ => ha1 m.castSucc)
    have h1 : 1 - (∏ m : Fin N, a m.castSucc) * a (Fin.last N) =
        (1 - ∏ m : Fin N, a m.castSucc) + (∏ m : Fin N, a m.castSucc) * (1 - a (Fin.last N)) := by
      ring
    have h2 : (∏ m : Fin N, a m.castSucc) * (1 - a (Fin.last N)) ≤ 1 * (1 - a (Fin.last N)) := by
      apply mul_le_mul_of_nonneg_right hprod1
      linarith [ha1 (Fin.last N)]
    have hprev := ih (fun m => a m.castSucc) (fun m => ha0 m.castSucc) (fun m => ha1 m.castSucc)
    linarith

private lemma grid_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    Monotone (fun k : ℕ => (k : ℝ) * T / (N : ℝ)) := by
  intro i j hij
  dsimp only
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT)
    (Nat.cast_nonneg _)

private lemma grid_sum_integral {T : ℝ} (N : ℕ) (hN : 0 < N) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 T) :
    ∑ m : Fin N, ∫ s in ((m : ℕ) : ℝ) * T / (N : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ), g s =
      ∫ s in (0 : ℝ)..T, g s := by
  let a : ℕ → ℝ := fun k => (k : ℝ) * T / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = T := by
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [a, hNr]
  have hpart : ∀ k ≤ N, IntervalIntegrable g volume (a 0) (a k) := by
    intro k hk
    by_cases hT0 : 0 ≤ T
    · have h0k : 0 ≤ a k := by dsimp [a]; positivity
      have hkN : a k ≤ T := by
        dsimp [a]
        calc (k : ℝ) * T / (N : ℝ) ≤ (N : ℝ) * T / (N : ℝ) :=
              grid_mono hT0 N hk
          _ = T := by
              have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
              field_simp [hNr]
      exact hg.mono_set (Set.uIcc_subset_uIcc (by rw [ha0]; exact Set.left_mem_uIcc)
        (Set.mem_uIcc_of_le h0k hkN))
    · push Not at hT0
      have h0k : a k ≤ 0 := by
        dsimp [a]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hT0.le) (Nat.cast_nonneg _)
      have hkN : T ≤ a k := by
        dsimp [a]
        have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        calc T = (N : ℝ) * T / (N : ℝ) := by field_simp [hNr]
          _ ≤ (k : ℝ) * T / (N : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hk) hT0.le) (Nat.cast_nonneg _)
      exact hg.mono_set (Set.uIcc_subset_uIcc (by rw [ha0]; exact Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inr ⟨hkN, h0k⟩)))
  have hint : ∀ k < N, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    have h1 := hpart k hk.le
    have h2 := hpart (k + 1) hk
    exact h1.symm.trans h2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  exact hsum

private lemma midpoint_diff_eq_sum {T : ℝ} (N : ℕ) (hN : 0 < N) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 T) :
    (∫ s in (0 : ℝ)..T, g s) -
      ∑ m : Fin N, (T / (N : ℝ)) * g (((m : ℝ) + 1 / 2) * T / (N : ℝ)) =
      ∑ m : Fin N,
        (∫ s in ((m : ℕ) : ℝ) * T / (N : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ),
          (g s - g (((m : ℝ) + 1 / 2) * T / (N : ℝ)))) := by
  have hsplit := grid_sum_integral N hN g hg
  rw [← hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  have hint_m : IntervalIntegrable g volume
      (((m : ℕ) : ℝ) * T / (N : ℝ)) ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) := by
    have hsub : Set.uIcc (((m : ℕ) : ℝ) * T / (N : ℝ)) ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) ⊆
        Set.uIcc 0 T := by
      have hm1 : ((m : ℕ) + 1 : ℕ) ≤ N := m.isLt
      by_cases hT0 : 0 ≤ T
      · have h0 : 0 ≤ ((m : ℕ) : ℝ) * T / (N : ℝ) := by positivity
        have h1 : ((m : ℕ) : ℝ) * T / (N : ℝ) ≤ ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) :=
          grid_mono hT0 N (Nat.le_succ _)
        have h2 : ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) ≤ T := by
          have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          calc ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) ≤ (N : ℝ) * T / (N : ℝ) :=
                grid_mono hT0 N hm1
            _ = T := by field_simp [hNr]
        rw [Set.uIcc_of_le h1, Set.uIcc_of_le hT0]
        exact Set.Icc_subset_Icc h0 h2
      · push Not at hT0
        have h2 : T ≤ ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) := by
          have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          calc T = (N : ℝ) * T / (N : ℝ) := by field_simp [hNr]
            _ ≤ ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hm1) hT0.le
        have h1 : ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ)) ≤ ((m : ℕ) : ℝ) * T / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (Nat.le_succ _)) hT0.le
        have h0 : ((m : ℕ) : ℝ) * T / (N : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hT0.le) (Nat.cast_nonneg _)
        rw [Set.uIcc_of_ge h1, Set.uIcc_of_ge hT0.le]
        exact Set.Icc_subset_Icc h2 h0
    exact hg.mono_set hsub
  rw [intervalIntegral.integral_sub hint_m intervalIntegrable_const]
  rw [intervalIntegral.integral_const]
  have hwidth : ((((m : ℕ) + 1 : ℕ) : ℝ) * T / (N : ℝ) - ((m : ℕ) : ℝ) * T / (N : ℝ)) =
      T / (N : ℝ) := by
    push_cast; ring
  rw [hwidth, smul_eq_mul]

private lemma intervalIntegral_pos_of_continuousOn {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ φ s)
    (hex : ∃ t₀ ∈ Set.Icc a b, 0 < φ t₀) :
    0 < ∫ s in a..b, φ s := by
  obtain ⟨t₀, ht₀, hpos⟩ := hex
  have hc := hcont t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc (φ t₀ / 2) (half_pos hpos)
  let u := max a (t₀ - δ / 2)
  let v := min b (t₀ + δ / 2)
  have huv : u < v := by
    dsimp [u, v]
    have ha_lt_t0 : a < t₀ + δ / 2 := by linarith [ht₀.1]
    have t0_lt_b : t₀ - δ / 2 < b := by linarith [ht₀.2]
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, t0_lt_b⟩, ⟨ha_lt_t0, by linarith⟩⟩
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hint_ab : IntervalIntegrable φ volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hint_au : IntervalIntegrable φ volume a u :=
    hint_ab.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc_of_le hau (huv.le.trans hvb)))
  have hint_uv : IntervalIntegrable φ volume u v :=
    hint_ab.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hau (huv.le.trans hvb)) (Set.mem_uIcc_of_le (hau.trans huv.le) hvb))
  have hint_vb : IntervalIntegrable φ volume v b :=
    hint_ab.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hau.trans huv.le) hvb) Set.right_mem_uIcc)
  have hsplit : ∫ s in a..b, φ s =
      (∫ s in a..u, φ s) + (∫ s in u..v, φ s) + (∫ s in v..b, φ s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have h1 : 0 ≤ ∫ s in a..u, φ s :=
    intervalIntegral.integral_nonneg hau (fun s hs => hnonneg s ⟨hs.1, hs.2.trans (huv.le.trans hvb)⟩)
  have h3 : 0 ≤ ∫ s in v..b, φ s :=
    intervalIntegral.integral_nonneg hvb (fun s hs => hnonneg s ⟨(hau.trans huv.le).trans hs.1, hs.2⟩)
  have h2_lower : ∀ s ∈ Set.Icc u v, φ t₀ / 2 ≤ φ s := by
    intro s hs
    have hs_ab : s ∈ Set.Icc a b := ⟨hau.trans hs.1, hs.2.trans hvb⟩
    have hs_dist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hs1 : t₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
      have hs2 : s ≤ t₀ + δ / 2 := hs.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hd := hδ hs_ab hs_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have h2 : 0 < ∫ s in u..v, φ s := by
    have hconst : ∫ _ in u..v, (φ t₀ / 2) ≤ ∫ s in u..v, φ s :=
      intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hint_uv h2_lower
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    have : 0 < (v - u) * (φ t₀ / 2) := mul_pos (sub_pos.mpr huv) (half_pos hpos)
    linarith
  linarith

end Helpers

section Part1

private lemma part1 (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n))
    (hT : 0 < T) (hκ_cont : ContinuousOn κ (Set.Icc 0 T))
    (hκ_nz : ∃ t₀ ∈ Set.Icc 0 T, κ (T - t₀) ≠ 0) :
    0 < ∫ s in (0 : ℝ)..T, ‖κ (T - s)‖ ∧
    ∀ (N : ℕ) (t : Fin N → ℝ) (w : Fin N → ℝ),
      (∀ m : Fin N, t m ∈ Set.Icc 0 T) →
      ∀ η : ℝ, 0 < η →
        ∃ f : ℝ → EuclideanSpace ℝ (Fin n),
          (∃ L : NNReal, LipschitzWith L f) ∧
          (∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T,
            ‖f s - f u‖ ≤ H * Real.sqrt |s - u|) ∧
          (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) ∧
          (∀ m : Fin N, f (t m) = 0) ∧
          (∫ s in (0 : ℝ)..T, ‖κ (T - s)‖) - η ≤
            |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
              ∑ m : Fin N, w m * inner ℝ (f (t m)) (κ (T - t m))| := by
  have hsub_cont : ContinuousOn (fun s => κ (T - s)) (Set.Icc 0 T) :=
    hκ_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩)
  have hnorm_cont : ContinuousOn (fun s => ‖κ (T - s)‖) (Set.Icc 0 T) := hsub_cont.norm
  obtain ⟨t₀, ht₀, hκt₀⟩ := hκ_nz
  have hIpos : 0 < ∫ s in (0 : ℝ)..T, ‖κ (T - s)‖ :=
    intervalIntegral_pos_of_continuousOn hT hnorm_cont (fun _ _ => norm_nonneg _)
      ⟨t₀, ht₀, norm_pos_iff.mpr hκt₀⟩
  refine ⟨hIpos, ?_⟩
  intro N t w ht_mem η hη
  have hbdd : BddAbove ((fun s => ‖κ (T - s)‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hnorm_cont).bddAbove
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max B₀ 1
  have hB_ge_1 : 1 ≤ B := le_max_right _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_1
  have hB_bound : ∀ s ∈ Set.Icc 0 T, ‖κ (T - s)‖ ≤ B :=
    fun s hs => (hB₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let ε₀ : ℝ := η / (4 * T)
  have hε₀ : 0 < ε₀ := div_pos hη (by positivity)
  have hunif : UniformContinuousOn (fun s => κ (T - s)) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hsub_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨r, hr_pos, hr⟩ := hunif ε₀ hε₀
  let M : ℕ := Nat.floor (T / r) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hstep_lt_r : T / (M : ℝ) < r := by
    have hlt : T / r < (Nat.floor (T / r) : ℝ) + 1 := Nat.lt_floor_add_one (T / r)
    have hM_eq : (M : ℝ) = (Nat.floor (T / r) : ℝ) + 1 := by dsimp [M]; push_cast; rfl
    rw [div_lt_iff₀ hM_real, hM_eq]
    rw [div_lt_iff₀ hr_pos] at hlt
    linarith
  let a : ℕ → ℝ := fun k => (k : ℝ) * T / (M : ℝ)
  let δ : ℝ := min (T / (4 * (M : ℝ))) (η / (8 * B * ((M : ℝ) + (N : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let ramp : Fin M → ℝ → ℝ := fun j s =>
    max 0 (min 1 (min ((s - a j) / δ) ((a (j + 1) - s) / δ)))
  let χ : ℝ → ℝ := fun s => ∏ m : Fin N, min 1 (|s - t m| / δ)
  let φ : Fin M → ℝ → ℝ := fun j s => ramp j s * χ s
  let u : Fin M → EuclideanSpace ℝ (Fin n) := fun j =>
    let v := κ (T - a j)
    if v = 0 then 0 else (‖v‖⁻¹) • v
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun s => ∑ j : Fin M, φ j s • u j
  have hu_norm : ∀ j : Fin M, ‖u j‖ ≤ 1 := by
    intro j
    dsimp [u]
    split_ifs with hv
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hχ_0 : ∀ s : ℝ, 0 ≤ χ s := fun s =>
    Finset.prod_nonneg (fun m _ => le_min zero_le_one (div_nonneg (abs_nonneg _) hδ_pos.le))
  have hχ_1 : ∀ s : ℝ, χ s ≤ 1 := fun s =>
    Finset.prod_le_one (fun m _ => le_min zero_le_one (div_nonneg (abs_nonneg _) hδ_pos.le))
      (fun _ _ => min_le_left _ _)
  have hramp_0 : ∀ j s, 0 ≤ ramp j s := fun _ _ => le_max_left _ _
  have hramp_1 : ∀ j s, ramp j s ≤ 1 := fun j s =>
    max_le zero_le_one (min_le_left _ _)
  have hφ_0 : ∀ j s, 0 ≤ φ j s := fun j s => mul_nonneg (hramp_0 j s) (hχ_0 s)
  have hφ_1 : ∀ j s, φ j s ≤ 1 := fun j s =>
    mul_le_one₀ (hramp_1 j s) (hχ_0 s) (hχ_1 s)
  have hramp_out : ∀ j : Fin M, ∀ s : ℝ, s ∉ Set.Ioo (a j) (a (j + 1)) → ramp j s = 0 := by
    intro j s hs
    simp only [Set.mem_Ioo, not_and, not_lt] at hs
    dsimp [ramp]
    by_cases hs1 : s ≤ a j
    · have : (s - a j) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1) hδ_pos.le
      exact max_eq_left (min_le_of_right_le (min_le_of_left_le this))
    · push Not at hs1
      have hs2 := hs hs1
      have : (a (j + 1) - s) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs2) hδ_pos.le
      exact max_eq_left (min_le_of_right_le (min_le_of_right_le this))
  have hφ_out : ∀ j : Fin M, ∀ s : ℝ, s ∉ Set.Ioo (a j) (a (j + 1)) → φ j s = 0 := by
    intro j s hs
    dsimp [φ]
    rw [hramp_out j s hs, zero_mul]
  have hf_tm : ∀ m : Fin N, f (t m) = 0 := by
    intro m
    have hχm : χ (t m) = 0 := by
      dsimp [χ]
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      simp
    dsimp [f, φ]
    simp [hχm]
  have hf_norm : ∀ s : ℝ, ‖f s‖ ≤ 1 := by
    intro s
    by_cases hex : ∃ j : Fin M, s ∈ Set.Ioo (a j) (a (j + 1))
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsum : f s = φ j₀ s • u j₀ := by
        dsimp [f]
        refine Finset.sum_eq_single j₀ ?_ (fun h => absurd (Finset.mem_univ j₀) h)
        intro k _ hkj
        have hdisj : s ∉ Set.Ioo (a k) (a (k + 1)) := by
          intro hk
          have hne : (k : ℕ) ≠ (j₀ : ℕ) := Fin.val_ne_of_ne hkj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : a (k + 1) ≤ a j₀ := grid_mono hT.le M (Nat.succ_le_of_lt hlt)
            linarith [hk.2, hj₀.1]
          · have hle : a (j₀ + 1) ≤ a k := grid_mono hT.le M (Nat.succ_le_of_lt hgt)
            linarith [hj₀.2, hk.1]
        rw [hφ_out k s hdisj, zero_smul]
      rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_0 j₀ s)]
      exact mul_le_one₀ (hφ_1 j₀ s) (norm_nonneg _) (hu_norm j₀)
    · push Not at hex
      have hzero : f s = 0 := by
        dsimp [f]
        refine Finset.sum_eq_zero ?_
        intro j _
        rw [hφ_out j s (hex j), zero_smul]
      rw [hzero, norm_zero]
      exact zero_le_one
  let Lδ : NNReal := ⟨1 / δ, by positivity⟩
  have hfactor_lip : ∀ m : Fin N, LipschitzWith Lδ (fun s => min 1 (|s - t m| / δ)) := by
    intro m
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have h1 : |min 1 (|x - t m| / δ) - min 1 (|y - t m| / δ)| ≤
        abs (|x - t m| / δ - |y - t m| / δ) := by
      have : ∀ p q : ℝ, |min 1 p - min 1 q| ≤ |p - q| := by
        intro p q
        rcases le_total 1 p with hp | hp <;> rcases le_total 1 q with hq | hq
        · simp [min_eq_left hp, min_eq_left hq]
        · rw [min_eq_left hp, min_eq_right hq, abs_of_nonneg (sub_nonneg.mpr hq),
            abs_of_nonneg (sub_nonneg.mpr (hq.trans hp))]; linarith
        · rw [min_eq_right hp, min_eq_left hq, abs_of_nonpos (sub_nonpos.mpr hp),
            abs_of_nonpos (sub_nonpos.mpr (hp.trans hq))]; linarith
        · rw [min_eq_right hp, min_eq_right hq]
      exact this _ _
    calc
      |min 1 (|x - t m| / δ) - min 1 (|y - t m| / δ)|
        ≤ abs (|x - t m| / δ - |y - t m| / δ) := h1
      _ = abs (|x - t m| - |y - t m|) / δ := by
        rw [← sub_div, abs_div, abs_of_pos hδ_pos]
      _ ≤ |(x - t m) - (y - t m)| / δ :=
        div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hδ_pos.le
      _ = (Lδ : ℝ) * |x - y| := by
        have : (x - t m) - (y - t m) = x - y := by ring
        rw [this]
        change |x - y| / δ = (1 / δ) * |x - y|
        ring
  have hχ_lip : LipschitzWith (N • Lδ) χ :=
    lipschitzWith_prod_unit _ Lδ hfactor_lip
      (fun m s => by
        rw [abs_of_nonneg (le_min zero_le_one (div_nonneg (abs_nonneg _) hδ_pos.le))]
        exact min_le_left _ _)
  have hramp_lip : ∀ j : Fin M, LipschitzWith Lδ (ramp j) := by
    intro j
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hmax : ∀ p q : ℝ, |max 0 p - max 0 q| ≤ |p - q| := by
      intro p q
      rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
      · rw [max_eq_right hp, max_eq_right hq]
      · rw [max_eq_right hp, max_eq_left hq, sub_zero, abs_of_nonneg hp,
          abs_of_nonneg (sub_nonneg.mpr (hq.trans hp))]; linarith
      · rw [max_eq_left hp, max_eq_right hq, zero_sub, abs_neg, abs_of_nonneg hq,
          abs_of_nonpos (sub_nonpos.mpr (hp.trans hq))]; linarith
      · simp [max_eq_left hp, max_eq_left hq]
    have hmin1 : ∀ p q : ℝ, |min 1 p - min 1 q| ≤ |p - q| := by
      intro p q
      rcases le_total 1 p with hp | hp <;> rcases le_total 1 q with hq | hq
      · simp [min_eq_left hp, min_eq_left hq]
      · rw [min_eq_left hp, min_eq_right hq, abs_of_nonneg (sub_nonneg.mpr hq),
          abs_of_nonneg (sub_nonneg.mpr (hq.trans hp))]; linarith
      · rw [min_eq_right hp, min_eq_left hq, abs_of_nonpos (sub_nonpos.mpr hp),
          abs_of_nonpos (sub_nonpos.mpr (hp.trans hq))]; linarith
      · rw [min_eq_right hp, min_eq_right hq]
    have hmin2 : ∀ p₁ p₂ q₁ q₂ : ℝ, |min p₁ p₂ - min q₁ q₂| ≤ max |p₁ - q₁| |p₂ - q₂| := by
      intro p₁ p₂ q₁ q₂
      rw [abs_le]
      have h1 : |p₁ - q₁| ≤ max |p₁ - q₁| |p₂ - q₂| := le_max_left _ _
      have h2 : |p₂ - q₂| ≤ max |p₁ - q₁| |p₂ - q₂| := le_max_right _ _
      rw [abs_le] at h1 h2
      rcases le_total p₁ p₂ with hp | hp <;> rcases le_total q₁ q₂ with hq | hq
      · rw [min_eq_left hp, min_eq_left hq]; constructor <;> linarith
      · rw [min_eq_left hp, min_eq_right hq]; constructor <;> linarith
      · rw [min_eq_right hp, min_eq_left hq]; constructor <;> linarith
      · rw [min_eq_right hp, min_eq_right hq]; constructor <;> linarith
    dsimp [ramp]
    calc
      |max 0 (min 1 (min ((x - a j) / δ) ((a (j + 1) - x) / δ))) -
          max 0 (min 1 (min ((y - a j) / δ) ((a (j + 1) - y) / δ)))|
        ≤ |min 1 (min ((x - a j) / δ) ((a (j + 1) - x) / δ)) -
            min 1 (min ((y - a j) / δ) ((a (j + 1) - y) / δ))| := hmax _ _
      _ ≤ |min ((x - a j) / δ) ((a (j + 1) - x) / δ) -
            min ((y - a j) / δ) ((a (j + 1) - y) / δ)| := hmin1 _ _
      _ ≤ max |(x - a j) / δ - (y - a j) / δ| |(a (j + 1) - x) / δ - (a (j + 1) - y) / δ| :=
        hmin2 _ _ _ _
      _ = (Lδ : ℝ) * |x - y| := by
        have e1 : (x - a j) / δ - (y - a j) / δ = (x - y) / δ := by ring
        have e2 : (a (j + 1) - x) / δ - (a (j + 1) - y) / δ = -(x - y) / δ := by ring
        rw [e1, e2, abs_div, abs_div, abs_neg, abs_of_pos hδ_pos, max_self]
        change |x - y| / δ = (1 / δ) * |x - y|
        ring
  have hφ_lip : ∀ j : Fin M, LipschitzWith (Lδ + N • Lδ) (φ j) := fun j =>
    lipschitzWith_mul_unit (hramp_lip j) hχ_lip
      (fun s => by rw [abs_of_nonneg (hramp_0 j s)]; exact hramp_1 j s)
      (fun s => by rw [abs_of_nonneg (hχ_0 s)]; exact hχ_1 s)
  have hf_lip : ∃ L : NNReal, LipschitzWith L f := by
    refine ⟨M • (Lδ + N • Lδ), ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    dsimp [f]
    calc
      dist (∑ j : Fin M, φ j x • u j) (∑ j : Fin M, φ j y • u j)
        = ‖∑ j : Fin M, (φ j x - φ j y) • u j‖ := by
          rw [dist_eq_norm, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl ?_; intro j _; rw [sub_smul]
      _ ≤ ∑ j : Fin M, ‖(φ j x - φ j y) • u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin M, (Lδ + N • Lδ : ℝ) * dist x y := by
        refine Finset.sum_le_sum ?_
        intro j _
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |φ j x - φ j y| * ‖u j‖ ≤ |φ j x - φ j y| * 1 :=
            mul_le_mul_of_nonneg_left (hu_norm j) (abs_nonneg _)
          _ = dist (φ j x) (φ j y) := by rw [mul_one, Real.dist_eq]
          _ ≤ (Lδ + N • Lδ : ℝ) * dist x y := (hφ_lip j).dist_le_mul x y
      _ = ((M • (Lδ + N • Lδ) : NNReal) : ℝ) * dist x y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  obtain ⟨L, hL⟩ := hf_lip
  have hf_holder : ∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Set.Icc 0 T, ∀ u' ∈ Set.Icc 0 T,
      ‖f s - f u'‖ ≤ H * Real.sqrt |s - u'| := by
    refine ⟨(L : ℝ) * Real.sqrt T, by positivity, ?_⟩
    intro s hs u' hu'
    calc
      ‖f s - f u'‖ = dist (f s) (f u') := (dist_eq_norm _ _).symm
      _ ≤ (L : ℝ) * dist s u' := hL.dist_le_mul s u'
      _ = (L : ℝ) * |s - u'| := by rw [Real.dist_eq]
      _ ≤ (L : ℝ) * (Real.sqrt T * Real.sqrt |s - u'|) :=
        mul_le_mul_of_nonneg_left (abs_sq_le_mul_sqrt hs hu') (NNReal.coe_nonneg L)
      _ = ((L : ℝ) * Real.sqrt T) * Real.sqrt |s - u'| := by ring
  have hf_cont : Continuous f := hL.continuous
  have hg_cont : ContinuousOn (fun s => inner ℝ (f s) (κ (T - s))) (Set.Icc 0 T) :=
    hf_cont.continuousOn.inner hsub_cont
  have hg_int : IntervalIntegrable (fun s => inner ℝ (f s) (κ (T - s))) volume 0 T :=
    hg_cont.intervalIntegrable_of_Icc hT.le
  have hnorm_int : IntervalIntegrable (fun s => ‖κ (T - s)‖) volume 0 T :=
    hnorm_cont.intervalIntegrable_of_Icc hT.le
  have hint_diff : IntervalIntegrable (fun s => ‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s))) volume 0 T :=
    hnorm_int.sub hg_int
  have hsplit_diff := grid_sum_integral M hM_pos (fun s => ‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s))) hint_diff
  have ha_Icc : ∀ j : Fin M, ∀ s ∈ Set.Icc (a j) (a (j + 1)), s ∈ Set.Icc 0 T := by
    intro j s hs
    have h0 : 0 ≤ a j := by dsimp [a]; positivity
    have h1 : a (j + 1) ≤ T := by
      dsimp [a]; rw [div_le_iff₀ hM_real]
      linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) hT.le]
    exact ⟨h0.trans hs.1, hs.2.trans h1⟩
  have h_err_j : ∀ j : Fin M,
      ∫ s in a j..a (j + 1), (‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s))) ≤
        2 * ε₀ * (T / (M : ℝ)) + B * ∫ s in a j..a (j + 1), (1 - φ j s) := by
    intro j
    have ha_le : a j ≤ a (j + 1) := grid_mono hT.le M (Nat.le_succ _)
    have haj_Icc : a j ∈ Set.Icc 0 T := ha_Icc j (a j) ⟨le_rfl, ha_le⟩
    have hint_j : IntervalIntegrable (fun s => ‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s))) volume (a j) (a (j + 1)) :=
      hint_diff.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hT.le]; exact haj_Icc)
        (by rw [Set.uIcc_of_le hT.le]; exact ha_Icc j _ ⟨ha_le, le_rfl⟩))
    have hφj_cont : Continuous (φ j) := (hφ_lip j).continuous
    have hint_rhs : IntervalIntegrable (fun s => 2 * ε₀ + B * (1 - φ j s)) volume (a j) (a (j + 1)) :=
      intervalIntegrable_const.add ((intervalIntegrable_const.sub (hφj_cont.intervalIntegrable (a j) (a (j + 1)))).const_mul B)
    have hpt : ∀ s ∈ Set.Icc (a j) (a (j + 1)),
        ‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s)) ≤ 2 * ε₀ + B * (1 - φ j s) := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T := ha_Icc j s hs
      by_cases hIoo : s ∈ Set.Ioo (a j) (a (j + 1))
      · have hfs_eq : f s = φ j s • u j := by
          dsimp [f]
          refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
          intro k _ hkj
          have hdisj : s ∉ Set.Ioo (a k) (a (k + 1)) := by
            intro hk
            have hne : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hkj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : a (k + 1) ≤ a j := grid_mono hT.le M (Nat.succ_le_of_lt hlt)
              linarith [hk.2, hIoo.1]
            · have hle : a (j + 1) ≤ a k := grid_mono hT.le M (Nat.succ_le_of_lt hgt)
              linarith [hIoo.2, hk.1]
          rw [hφ_out k s hdisj, zero_smul]
        have hdist : dist s (a j) < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have hdiff : a (j + 1) - a j = T / (M : ℝ) := by dsimp [a]; push_cast; ring
          linarith [hIoo.2]
        have hκ_close : ‖κ (T - s) - κ (T - a j)‖ < ε₀ := by
          simpa [dist_eq_norm] using hr s hs_Icc (a j) haj_Icc hdist
        have huv_eq : inner ℝ (u j) (κ (T - a j)) = ‖κ (T - a j)‖ := by
          dsimp [u]
          split_ifs with hv
          · simp [hv]
          · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
              sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hv)]
        have hdiff_v : ‖κ (T - s)‖ - ‖κ (T - a j)‖ ≤ ε₀ :=
          (norm_sub_norm_le _ _).trans hκ_close.le
        have hinner_diff : |inner ℝ (u j) (κ (T - s) - κ (T - a j))| ≤ ε₀ :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right (hu_norm j) (norm_nonneg _)).trans (by linarith))
        have hinner_u : ‖κ (T - s)‖ - 2 * ε₀ ≤ inner ℝ (u j) (κ (T - s)) := by
          have hsub : inner ℝ (u j) (κ (T - s)) =
              inner ℝ (u j) (κ (T - a j)) + inner ℝ (u j) (κ (T - s) - κ (T - a j)) := by
            rw [← inner_add_right]; congr 1; abel
          rw [hsub, huv_eq]
          linarith [(abs_le.mp hinner_diff).1]
        have h1_m : 0 ≤ 1 - φ j s := sub_nonneg.mpr (hφ_1 j s)
        have hinner_f : inner ℝ (f s) (κ (T - s)) = φ j s * inner ℝ (u j) (κ (T - s)) := by
          rw [hfs_eq, real_inner_smul_left]
        have hsplit1 : ‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s)) =
            (‖κ (T - s)‖ - inner ℝ (u j) (κ (T - s))) +
              (1 - φ j s) * inner ℝ (u j) (κ (T - s)) := by
          rw [hinner_f]; ring
        have hbound2 : (1 - φ j s) * inner ℝ (u j) (κ (T - s)) ≤ (1 - φ j s) * B := by
          apply mul_le_mul_of_nonneg_left _ h1_m
          calc inner ℝ (u j) (κ (T - s)) ≤ ‖u j‖ * ‖κ (T - s)‖ := real_inner_le_norm _ _
            _ ≤ 1 * B := mul_le_mul (hu_norm j) (hB_bound s hs_Icc) (norm_nonneg _) zero_le_one
            _ = B := one_mul B
        linarith
      · have hzero_all : ∀ k : Fin M, φ k s = 0 := by
          intro k
          refine hφ_out k s ?_
          intro hk
          have hne : (k : ℕ) ≠ (j : ℕ) := by
            intro heq
            exact hIoo (Fin.ext heq ▸ hk)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : a (k + 1) ≤ a j := grid_mono hT.le M (Nat.succ_le_of_lt hlt)
            linarith [hk.2, hs.1]
          · have hle : a (j + 1) ≤ a k := grid_mono hT.le M (Nat.succ_le_of_lt hgt)
            linarith [hs.2, hk.1]
        have hfs0 : f s = 0 := by
          dsimp [f]
          refine Finset.sum_eq_zero ?_
          intro k _
          rw [hzero_all k, zero_smul]
        rw [hfs0, inner_zero_left, sub_zero, hzero_all j, sub_zero, mul_one]
        linarith [hB_bound s hs_Icc]
    have hmono := intervalIntegral.integral_mono_on ha_le hint_j hint_rhs hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_const.sub (hφj_cont.intervalIntegrable (a j) (a (j + 1)))).const_mul B),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
    have hwidth : a (j + 1) - a j = T / (M : ℝ) := by dsimp [a]; push_cast; ring
    rw [hwidth] at hmono
    linarith
  have hramp_int : ∀ j : Fin M, ∫ s in a j..a (j + 1), (1 - ramp j s) ≤ 2 * δ := by
    intro j
    have ha_le : a j ≤ a (j + 1) := grid_mono hT.le M (Nat.le_succ _)
    have hwidth : a (j + 1) - a j = T / (M : ℝ) := by dsimp [a]; push_cast; ring
    have h2δ : 2 * δ ≤ T / (M : ℝ) := by
      have hδ1 : δ ≤ T / (4 * (M : ℝ)) := min_le_left _ _
      have hdiv : T / (4 * (M : ℝ)) = (T / (M : ℝ)) / 4 := by ring
      linarith
    have hmid1 : a j ≤ a j + δ := le_add_of_nonneg_right hδ_pos.le
    have hmid2 : a j + δ ≤ a (j + 1) - δ := by linarith
    have hmid3 : a (j + 1) - δ ≤ a (j + 1) := sub_le_self _ hδ_pos.le
    have hint : IntervalIntegrable (fun s => 1 - ramp j s) volume (a j) (a (j + 1)) :=
      intervalIntegrable_const.sub ((hramp_lip j).continuous.intervalIntegrable (a j) (a (j + 1)))
    have h12 : IntervalIntegrable (fun s => 1 - ramp j s) volume (a j) (a j + δ) :=
      hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hmid1 (hmid2.trans hmid3)))
    have h23 : IntervalIntegrable (fun s => 1 - ramp j s) volume (a j + δ) (a (j + 1) - δ) :=
      hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hmid1 (hmid2.trans hmid3))
        (Set.mem_uIcc_of_le (hmid1.trans hmid2) hmid3))
    have h34 : IntervalIntegrable (fun s => 1 - ramp j s) volume (a (j + 1) - δ) (a (j + 1)) :=
      hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hmid1.trans hmid2) hmid3) Set.right_mem_uIcc)
    have hsplit_r : ∫ s in a j..a (j + 1), (1 - ramp j s) =
        (∫ s in a j..a j + δ, (1 - ramp j s)) +
        (∫ s in a j + δ..a (j + 1) - δ, (1 - ramp j s)) +
        (∫ s in a (j + 1) - δ..a (j + 1), (1 - ramp j s)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals h12 h23,
        intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34]
    have ha_int : ∫ s in a j..a j + δ, (1 - ramp j s) ≤ δ := by
      have hle := intervalIntegral.integral_mono_on hmid1 h12 intervalIntegrable_const
        (fun s _ => sub_le_self 1 (hramp_0 j s))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hb_int : ∫ s in a (j + 1) - δ..a (j + 1), (1 - ramp j s) ≤ δ := by
      have hle := intervalIntegral.integral_mono_on hmid3 h34 intervalIntegrable_const
        (fun s _ => sub_le_self 1 (hramp_0 j s))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hc_int : ∫ s in a j + δ..a (j + 1) - δ, (1 - ramp j s) = 0 := by
      have hzero : ∫ s in a j + δ..a (j + 1) - δ, (1 - ramp j s) =
          ∫ _ in a j + δ..a (j + 1) - δ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_
        intro s hs
        rw [Set.uIcc_of_le hmid2] at hs
        have hs1 : 1 ≤ (s - a j) / δ := (one_le_div hδ_pos).mpr (by linarith [hs.1])
        have hs2 : 1 ≤ (a (j + 1) - s) / δ := (one_le_div hδ_pos).mpr (by linarith [hs.2])
        have hr1 : ramp j s = 1 := by
          dsimp [ramp]
          rw [min_eq_left (le_min hs1 hs2)]
          exact max_eq_right zero_le_one
        linarith
      rw [hzero, intervalIntegral.integral_zero]
    linarith
  have hχ_int : ∀ m : Fin N, ∫ s in (0 : ℝ)..T, (1 - min 1 (|s - t m| / δ)) ≤ 2 * δ := by
    intro m
    let u₀ := max 0 (t m - δ)
    let v₀ := min T (t m + δ)
    have ht_m := ht_mem m
    have h0u : 0 ≤ u₀ := le_max_left _ _
    have hvT : v₀ ≤ T := min_le_left _ _
    have huv : u₀ ≤ v₀ :=
      max_le (le_min hT.le (by linarith [ht_m.1, hδ_pos]))
        (le_min (by linarith [ht_m.2, hδ_pos]) (by linarith [hδ_pos]))
    have hint_m : IntervalIntegrable (fun s => 1 - min 1 (|s - t m| / δ)) volume 0 T :=
      intervalIntegrable_const.sub ((hfactor_lip m).continuous.intervalIntegrable 0 T)
    have h01 : IntervalIntegrable (fun s => 1 - min 1 (|s - t m| / δ)) volume 0 u₀ :=
      hint_m.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le h0u (huv.trans hvT)))
    have h12 : IntervalIntegrable (fun s => 1 - min 1 (|s - t m| / δ)) volume u₀ v₀ :=
      hint_m.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le h0u (huv.trans hvT))
        (Set.mem_uIcc_of_le (h0u.trans huv) hvT))
    have h23 : IntervalIntegrable (fun s => 1 - min 1 (|s - t m| / δ)) volume v₀ T :=
      hint_m.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (h0u.trans huv) hvT) Set.right_mem_uIcc)
    have hsplit_m : ∫ s in (0 : ℝ)..T, (1 - min 1 (|s - t m| / δ)) =
        (∫ s in (0 : ℝ)..u₀, (1 - min 1 (|s - t m| / δ))) +
        (∫ s in u₀..v₀, (1 - min 1 (|s - t m| / δ))) +
        (∫ s in v₀..T, (1 - min 1 (|s - t m| / δ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals h01 h12,
        intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23]
    have ha0 : ∫ s in (0 : ℝ)..u₀, (1 - min 1 (|s - t m| / δ)) = 0 := by
      by_cases htm : t m - δ ≤ 0
      · have hu0 : u₀ = 0 := max_eq_left htm
        rw [hu0, intervalIntegral.integral_same]
      · push Not at htm
        have hu0 : u₀ = t m - δ := max_eq_right htm.le
        have hzero : ∫ s in (0 : ℝ)..u₀, (1 - min 1 (|s - t m| / δ)) =
            ∫ _ in (0 : ℝ)..u₀, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          intro s hs
          rw [Set.uIcc_of_le h0u] at hs
          have hsu : s ≤ t m - δ := by rw [← hu0]; exact hs.2
          have habs : 1 ≤ |s - t m| / δ := (one_le_div hδ_pos).mpr (by rw [abs_of_nonpos (by linarith)]; linarith)
          dsimp only
          rw [min_eq_left habs, sub_self]
        rw [hzero, intervalIntegral.integral_zero]
    have hb0 : ∫ s in v₀..T, (1 - min 1 (|s - t m| / δ)) = 0 := by
      by_cases htm : T ≤ t m + δ
      · have hvT' : v₀ = T := min_eq_left htm
        rw [hvT', intervalIntegral.integral_same]
      · push Not at htm
        have hvT' : v₀ = t m + δ := min_eq_right htm.le
        have hzero : ∫ s in v₀..T, (1 - min 1 (|s - t m| / δ)) =
            ∫ _ in v₀..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          intro s hs
          rw [Set.uIcc_of_le hvT] at hs
          have hsv : t m + δ ≤ s := by rw [← hvT']; exact hs.1
          have habs : 1 ≤ |s - t m| / δ := (one_le_div hδ_pos).mpr (by rw [abs_of_nonneg (by linarith)]; linarith)
          dsimp only
          rw [min_eq_left habs, sub_self]
        rw [hzero, intervalIntegral.integral_zero]
    have hmid_le : ∫ s in u₀..v₀, (1 - min 1 (|s - t m| / δ)) ≤ 2 * δ := by
      have hle := intervalIntegral.integral_mono_on huv h12 intervalIntegrable_const
        (fun s _ => sub_le_self 1 (le_min zero_le_one (div_nonneg (abs_nonneg _) hδ_pos.le)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hv_u : v₀ - u₀ ≤ 2 * δ := by
        have h1 : v₀ ≤ t m + δ := min_le_right _ _
        have h2 : t m - δ ≤ u₀ := le_max_right _ _
        linarith
      linarith
    linarith
  have h_sum_phi : ∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - φ j s) ≤ 2 * ((M : ℝ) + (N : ℝ)) * δ := by
    have h_each : ∀ j : Fin M,
        ∫ s in a j..a (j + 1), (1 - φ j s) ≤
          (∫ s in a j..a (j + 1), (1 - ramp j s)) +
            ∑ m : Fin N, ∫ s in a j..a (j + 1), (1 - min 1 (|s - t m| / δ)) := by
      intro j
      have ha_le : a j ≤ a (j + 1) := grid_mono hT.le M (Nat.le_succ _)
      have h1 : IntervalIntegrable (fun s => 1 - φ j s) volume (a j) (a (j + 1)) :=
        intervalIntegrable_const.sub ((hφ_lip j).continuous.intervalIntegrable (a j) (a (j + 1)))
      have hsum_cont : Continuous (fun s => ∑ m : Fin N, (1 - min 1 (|s - t m| / δ))) :=
        continuous_finsetSum _ (fun m _ => continuous_const.sub (hfactor_lip m).continuous)
      have h2 : IntervalIntegrable (fun s => (1 - ramp j s) + ∑ m : Fin N, (1 - min 1 (|s - t m| / δ)))
          volume (a j) (a (j + 1)) :=
        (intervalIntegrable_const.sub ((hramp_lip j).continuous.intervalIntegrable (a j) (a (j + 1)))).add
          (hsum_cont.intervalIntegrable (a j) (a (j + 1)))
      have hpt : ∀ s ∈ Set.Icc (a j) (a (j + 1)),
          1 - φ j s ≤ (1 - ramp j s) + ∑ m : Fin N, (1 - min 1 (|s - t m| / δ)) := by
        intro s _
        have hprod1 : 1 - φ j s = (1 - ramp j s) + ramp j s * (1 - χ s) := by
          dsimp [φ]; ring
        have hprod2 : ramp j s * (1 - χ s) ≤ 1 * (1 - χ s) := by
          apply mul_le_mul_of_nonneg_right (hramp_1 j s)
          linarith [hχ_1 s]
        have hprod3 : 1 - χ s ≤ ∑ m : Fin N, (1 - min 1 (|s - t m| / δ)) :=
          one_sub_prod_le_sum (fun m => min 1 (|s - t m| / δ))
            (fun m => le_min zero_le_one (div_nonneg (abs_nonneg _) hδ_pos.le))
            (fun m => min_le_left _ _)
        linarith
      have hmono := intervalIntegral.integral_mono_on ha_le h1 h2 hpt
      rw [intervalIntegral.integral_add
          (intervalIntegrable_const.sub ((hramp_lip j).continuous.intervalIntegrable (a j) (a (j + 1))))
          (hsum_cont.intervalIntegrable (a j) (a (j + 1))),
        intervalIntegral.integral_finsetSum (fun m _ =>
          intervalIntegrable_const.sub ((hfactor_lip m).continuous.intervalIntegrable (a j) (a (j + 1))))] at hmono
      exact hmono
    calc
      ∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - φ j s)
        ≤ ∑ j : Fin M, ((∫ s in a j..a (j + 1), (1 - ramp j s)) +
            ∑ m : Fin N, ∫ s in a j..a (j + 1), (1 - min 1 (|s - t m| / δ))) :=
          Finset.sum_le_sum (fun j _ => h_each j)
      _ = (∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - ramp j s)) +
          ∑ m : Fin N, ∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - min 1 (|s - t m| / δ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = (∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - ramp j s)) +
          ∑ m : Fin N, ∫ s in (0 : ℝ)..T, (1 - min 1 (|s - t m| / δ)) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro m _
          exact grid_sum_integral M hM_pos _
            (intervalIntegrable_const.sub ((hfactor_lip m).continuous.intervalIntegrable 0 T))
      _ ≤ (∑ _ : Fin M, 2 * δ) + ∑ _ : Fin N, 2 * δ := by
          refine add_le_add (Finset.sum_le_sum (fun j _ => hramp_int j))
            (Finset.sum_le_sum (fun m _ => hχ_int m))
      _ = 2 * ((M : ℝ) + (N : ℝ)) * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have htotal_err : (∫ s in (0 : ℝ)..T, ‖κ (T - s)‖) - (∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) ≤ η := by
    have heq : (∫ s in (0 : ℝ)..T, ‖κ (T - s)‖) - (∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) =
        ∑ j : Fin M, ∫ s in a j..a (j + 1), (‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s))) := by
      rw [← intervalIntegral.integral_sub hnorm_int hg_int, hsplit_diff]
    rw [heq]
    calc
      ∑ j : Fin M, ∫ s in a j..a (j + 1), (‖κ (T - s)‖ - inner ℝ (f s) (κ (T - s)))
        ≤ ∑ j : Fin M, (2 * ε₀ * (T / (M : ℝ)) + B * ∫ s in a j..a (j + 1), (1 - φ j s)) :=
          Finset.sum_le_sum (fun j _ => h_err_j j)
      _ = (∑ _ : Fin M, 2 * ε₀ * (T / (M : ℝ))) + B * ∑ j : Fin M, ∫ s in a j..a (j + 1), (1 - φ j s) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * ε₀ * T + B * (2 * ((M : ℝ) + (N : ℝ)) * δ) := by
          have hfirst : ∑ _ : Fin M, 2 * ε₀ * (T / (M : ℝ)) = 2 * ε₀ * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hM_real.ne']
          rw [hfirst]
          gcongr
      _ ≤ η / 2 + η / 2 := by
          have h1 : 2 * ε₀ * T = η / 2 := by dsimp [ε₀]; field_simp [hT.ne']; norm_num
          have h2 : B * (2 * ((M : ℝ) + (N : ℝ)) * δ) ≤ η / 2 := by
            have hδ2 : δ ≤ η / (8 * B * ((M : ℝ) + (N : ℝ) + 1)) := min_le_right _ _
            have hMN : (M : ℝ) + (N : ℝ) + 1 ≠ 0 := by positivity
            have hprod : 2 * ((M : ℝ) + (N : ℝ)) * δ ≤
                2 * ((M : ℝ) + (N : ℝ) + 1) * (η / (8 * B * ((M : ℝ) + (N : ℝ) + 1))) :=
              mul_le_mul (by linarith) hδ2 hδ_pos.le (by positivity)
            calc B * (2 * ((M : ℝ) + (N : ℝ)) * δ)
                ≤ B * (2 * ((M : ℝ) + (N : ℝ) + 1) * (η / (8 * B * ((M : ℝ) + (N : ℝ) + 1)))) :=
                  mul_le_mul_of_nonneg_left hprod hB_pos.le
              _ = η / 4 := by
                  field_simp [hB_pos.ne', hMN]
                  norm_num
              _ ≤ η / 2 := by linarith
          exact add_le_add h1.le h2
      _ = η := by ring
  refine ⟨f, ⟨L, hL⟩, hf_holder, fun s _ => hf_norm s, hf_tm, ?_⟩
  have hsum0 : ∑ m : Fin N, w m * inner ℝ (f (t m)) (κ (T - t m)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m _
    rw [hf_tm m, inner_zero_left, mul_zero]
  rw [hsum0, sub_zero]
  exact (le_abs_self _).trans' (by linarith)

end Part1

section Part2

private lemma part2 (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n))
    (Lκ : NNReal) (M : ℝ) (hT : 0 < T) (hκ_lip : LipschitzOnWith Lκ κ (Set.Icc 0 T))
    (hM : 0 ≤ M) :
    ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
      0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / ε ^ 2) ∧
      (∀ ε : ℝ, 0 < ε →
        (∀ m : Fin (N ε), t ε m ∈ Set.Icc 0 T) ∧
        Monotone (t ε) ∧
        ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
          (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) →
          (∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T, ‖f s - f u‖ ≤ M * Real.sqrt |s - u|) →
          |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
            ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T - t ε m))| < ε) := by
  have hκ_cont : ContinuousOn κ (Set.Icc 0 T) := hκ_lip.continuousOn
  have hsub_cont : ContinuousOn (fun s => κ (T - s)) (Set.Icc 0 T) :=
    hκ_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩)
  have hbdd : BddAbove ((fun s => ‖κ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hκ_cont.norm).bddAbove
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ s ∈ Set.Icc 0 T, ‖κ s‖ ≤ B :=
    fun s hs => (hB₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let K : ℝ := T * (M * B + (Lκ : ℝ) * Real.sqrt T) * Real.sqrt T + 1
  have hK_pos : 0 < K := by positivity
  let N : ℝ → ℕ := fun ε => Nat.ceil ((K / ε) ^ 2) + 1
  let t : ∀ ε : ℝ, Fin (N ε) → ℝ := fun ε m => ((m : ℝ) + 1 / 2) * T / (N ε : ℝ)
  let w : ∀ ε : ℝ, Fin (N ε) → ℝ := fun ε _ => T / (N ε : ℝ)
  let C : ℝ := K ^ 2 + 2
  refine ⟨N, t, w, C, by positivity, ?_, ?_⟩
  · intro ε hε hε1
    have hceil : (Nat.ceil ((K / ε) ^ 2) : ℝ) < (K / ε) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_le : (N ε : ℝ) ≤ (K / ε) ^ 2 + 2 := by
      dsimp [N]; push_cast; linarith
    have h1_le : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε), one_mul]
      exact pow_le_one₀ hε.le hε1
    calc
      (N ε : ℝ) ≤ K ^ 2 / ε ^ 2 + 2 := by
        have : (K / ε) ^ 2 = K ^ 2 / ε ^ 2 := by ring
        linarith
      _ ≤ K ^ 2 / ε ^ 2 + 2 * (1 / ε ^ 2) := by linarith
      _ = C / ε ^ 2 := by dsimp [C]; ring
  · intro ε hε
    have hN_pos : 0 < N ε := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N ε : ℝ) := Nat.cast_pos.mpr hN_pos
    refine ⟨?_, ?_, ?_⟩
    · intro m
      dsimp [t]
      constructor
      · positivity
      · rw [div_le_iff₀ hN_real]
        have hm : (m : ℝ) + 1 / 2 ≤ (N ε : ℝ) := by
          have h1 : ((m : ℕ) + 1 : ℕ) ≤ N ε := m.isLt
          have h2 : (m : ℝ) + 1 ≤ (N ε : ℝ) := by exact_mod_cast h1
          linarith
        linarith [mul_le_mul_of_nonneg_right hm hT.le]
    · intro m₁ m₂ hm
      dsimp [t]
      have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
      gcongr
    · intro f hf_norm hf_hold
      have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro r hr
        by_cases hM0 : M = 0
        · refine ⟨1, zero_lt_one, fun u hu _ => ?_⟩
          have hd := hf_hold u hu s hs
          rw [hM0, zero_mul] at hd
          exact lt_of_le_of_lt ((dist_eq_norm _ _).trans_le hd) hr
        · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
          refine ⟨(r / M) ^ 2, by positivity, fun u hu hdu => ?_⟩
          rw [Real.dist_eq] at hdu
          rw [dist_eq_norm]
          calc ‖f u - f s‖ ≤ M * Real.sqrt |u - s| := hf_hold u hu s hs
            _ < M * Real.sqrt ((r / M) ^ 2) := by
              gcongr
            _ = M * (r / M) := by rw [Real.sqrt_sq (by positivity)]
            _ = r := by field_simp [hM_pos.ne']
      let g : ℝ → ℝ := fun s => inner ℝ (f s) (κ (T - s))
      have hg_cont : ContinuousOn g (Set.Icc 0 T) := hf_cont.inner hsub_cont
      have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
      rw [show (∫ s in (0 : ℝ)..T, g s) - ∑ m : Fin (N ε), w ε m * g (t ε m) =
          ∑ m : Fin (N ε), ∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ),
            (g s - g (t ε m)) from midpoint_diff_eq_sum (N ε) hN_pos g hg_int]
      have hterm : ∀ m : Fin (N ε),
          |∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ),
            (g s - g (t ε m))| ≤
            (T / (N ε : ℝ)) * ((K - 1) / (T * Real.sqrt (N ε : ℝ))) := by
        intro m
        let a := ((m : ℕ) : ℝ) * T / (N ε : ℝ)
        let b := (((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ)
        have hab : a ≤ b := grid_mono hT.le (N ε) (Nat.le_succ _)
        have hab_Icc : ∀ s ∈ Set.Icc a b, s ∈ Set.Icc 0 T := by
          intro s hs
          have h0 : 0 ≤ a := by dsimp [a]; positivity
          have h1 : b ≤ T := by
            dsimp [b]; rw [div_le_iff₀ hN_real]
            linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m.isLt) hT.le]
          exact ⟨h0.trans hs.1, hs.2.trans h1⟩
        have htm_Icc : t ε m ∈ Set.Icc 0 T := by
          refine hab_Icc (t ε m) ?_
          dsimp [a, b, t]
          constructor <;> apply div_le_div_of_nonneg_right _ hN_real.le
          · exact mul_le_mul_of_nonneg_right (by linarith) hT.le
          · push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hT.le
        have hpt : ∀ s ∈ Set.Icc a b,
            |g s - g (t ε m)| ≤ (K - 1) / (T * Real.sqrt (N ε : ℝ)) := by
          intro s hs
          have hs_Icc := hab_Icc s hs
          have hdist : |s - t ε m| ≤ T / (N ε : ℝ) := by
            have hba : b - a = T / (N ε : ℝ) := by dsimp [a, b]; push_cast; ring
            have htm_ab : t ε m ∈ Set.Icc a b := by
              dsimp [a, b, t]
              constructor <;> apply div_le_div_of_nonneg_right _ hN_real.le
              · exact mul_le_mul_of_nonneg_right (by linarith) hT.le
              · push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hT.le
            rw [abs_le]
            constructor <;> linarith [hs.1, hs.2, htm_ab.1, htm_ab.2, hba]
          have hsqrt_le : Real.sqrt |s - t ε m| ≤ Real.sqrt T / Real.sqrt (N ε : ℝ) := by
            rw [← Real.sqrt_div hT.le]
            exact Real.sqrt_le_sqrt hdist
          have hlin_le : |s - t ε m| ≤ T / Real.sqrt (N ε : ℝ) := by
            have h1 : (Real.sqrt (N ε : ℝ)) ≤ (N ε : ℝ) := by
              have hge1 : (1 : ℝ) ≤ (N ε : ℝ) := by exact_mod_cast hN_pos
              calc Real.sqrt (N ε : ℝ) ≤ Real.sqrt ((N ε : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith)
                _ = (N ε : ℝ) := Real.sqrt_sq hN_real.le
            calc |s - t ε m| ≤ T / (N ε : ℝ) := hdist
              _ ≤ T / Real.sqrt (N ε : ℝ) := by gcongr
          have hTs_Icc : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs_Icc.2, sub_le_self T hs_Icc.1⟩
          have hTtm_Icc : T - t ε m ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr htm_Icc.2, sub_le_self T htm_Icc.1⟩
          have hlip_κ : ‖κ (T - s) - κ (T - t ε m)‖ ≤ (Lκ : ℝ) * |s - t ε m| := by
            have h := hκ_lip.dist_le_mul (T - s) hTs_Icc (T - t ε m) hTtm_Icc
            rw [dist_eq_norm, Real.dist_eq] at h
            have heq : (T - s) - (T - t ε m) = -(s - t ε m) := by ring
            rwa [heq, abs_neg] at h
          have hsplit : g s - g (t ε m) =
              inner ℝ (f s - f (t ε m)) (κ (T - s)) +
              inner ℝ (f (t ε m)) (κ (T - s) - κ (T - t ε m)) := by
            dsimp [g]
            rw [inner_sub_left, inner_sub_right]
            ring
          calc
            |g s - g (t ε m)|
              ≤ |inner ℝ (f s - f (t ε m)) (κ (T - s))| +
                |inner ℝ (f (t ε m)) (κ (T - s) - κ (T - t ε m))| := by rw [hsplit]; exact abs_add_le _ _
            _ ≤ ‖f s - f (t ε m)‖ * ‖κ (T - s)‖ +
                ‖f (t ε m)‖ * ‖κ (T - s) - κ (T - t ε m)‖ :=
                add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            _ ≤ (M * Real.sqrt |s - t ε m|) * B + 1 * ((Lκ : ℝ) * |s - t ε m|) := by
                gcongr
                · exact hf_hold s hs_Icc (t ε m) htm_Icc
                · exact hB_bound (T - s) hTs_Icc
                · exact hf_norm (t ε m) htm_Icc
            _ ≤ M * B * (Real.sqrt T / Real.sqrt (N ε : ℝ)) +
                (Lκ : ℝ) * (T / Real.sqrt (N ε : ℝ)) := by
                have hM0 : 0 ≤ M * B := mul_nonneg hM hB_nonneg
                have hL0 : (0 : ℝ) ≤ Lκ := NNReal.coe_nonneg Lκ
                have h1 : (M * Real.sqrt |s - t ε m|) * B ≤ M * B * (Real.sqrt T / Real.sqrt (N ε : ℝ)) := by
                  calc (M * Real.sqrt |s - t ε m|) * B = (M * B) * Real.sqrt |s - t ε m| := by ring
                    _ ≤ (M * B) * (Real.sqrt T / Real.sqrt (N ε : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hM0
                have h2 : 1 * ((Lκ : ℝ) * |s - t ε m|) ≤ (Lκ : ℝ) * (T / Real.sqrt (N ε : ℝ)) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left hlin_le hL0
                exact add_le_add h1 h2
            _ = (K - 1) / (T * Real.sqrt (N ε : ℝ)) := by
                have hT_sq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
                have hrN : Real.sqrt (N ε : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real).ne'
                calc M * B * (Real.sqrt T / Real.sqrt (N ε : ℝ)) + (Lκ : ℝ) * (T / Real.sqrt (N ε : ℝ))
                    = (T * (M * B * Real.sqrt T + (Lκ : ℝ) * T)) / (T * Real.sqrt (N ε : ℝ)) := by
                      field_simp [hT.ne', hrN]
                  _ = (T * (M * B * Real.sqrt T + (Lκ : ℝ) * (Real.sqrt T * Real.sqrt T))) /
                        (T * Real.sqrt (N ε : ℝ)) := by
                      rw [hT_sq]
                  _ = (K - 1) / (T * Real.sqrt (N ε : ℝ)) := by
                      dsimp [K]; ring
        have hint_ab : IntervalIntegrable (fun s => g s - g (t ε m)) volume a b :=
          (hg_cont.mono (fun s hs => hab_Icc s hs)).intervalIntegrable_of_Icc hab |>.sub
            intervalIntegrable_const
        calc
          |∫ s in a..b, (g s - g (t ε m))|
            ≤ ∫ s in a..b, |g s - g (t ε m)| := intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ _ in a..b, ((K - 1) / (T * Real.sqrt (N ε : ℝ))) :=
            intervalIntegral.integral_mono_on hab hint_ab.abs intervalIntegrable_const hpt
          _ = (T / (N ε : ℝ)) * ((K - 1) / (T * Real.sqrt (N ε : ℝ))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hba : b - a = T / (N ε : ℝ) := by dsimp [a, b]; push_cast; ring
            rw [hba]
      calc
        |∑ m : Fin (N ε), ∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ),
            (g s - g (t ε m))|
          ≤ ∑ m : Fin (N ε), |∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ),
              (g s - g (t ε m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (N ε), (T / (N ε : ℝ)) * ((K - 1) / (T * Real.sqrt (N ε : ℝ))) :=
          Finset.sum_le_sum (fun m _ => hterm m)
        _ = (K - 1) / Real.sqrt (N ε : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrN : Real.sqrt (N ε : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real).ne'
          field_simp [hT.ne', hN_real.ne', hrN]
        _ < K / Real.sqrt (N ε : ℝ) := by
          gcongr; linarith
        _ ≤ ε := by
          have hN_gt : (K / ε) ^ 2 < (N ε : ℝ) := by
            have h1 : (K / ε) ^ 2 ≤ (Nat.ceil ((K / ε) ^ 2) : ℝ) := Nat.le_ceil _
            dsimp [N]; push_cast; linarith
          have hsq : K / ε < Real.sqrt (N ε : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ K / ε)]
            exact Real.sqrt_lt_sqrt (by positivity) hN_gt
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_real)]
          rw [div_lt_iff₀ hε] at hsq
          nlinarith

end Part2

section Part3

private lemma inner_contDiff_sub {n : ℕ} {T : ℝ} {f κ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hκ : ContDiff ℝ 2 κ) :
    ContDiff ℝ 2 (fun s => inner ℝ (f s) (κ (T - s))) :=
  ContDiff.inner ℝ hf (hκ.comp (contDiff_const.sub contDiff_id))

private lemma deriv_inner_sub {n : ℕ} {T : ℝ} {f κ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hκ : ContDiff ℝ 2 κ) (s : ℝ) :
    deriv (fun u => inner ℝ (f u) (κ (T - u))) s =
      inner ℝ (deriv f s) (κ (T - s)) - inner ℝ (f s) (deriv κ (T - s)) := by
  have h1 : HasDerivAt f (deriv f s) s :=
    (hf.differentiable (by decide)).differentiableAt.hasDerivAt
  have hsub : HasDerivAt (fun u => T - u) (-1) s :=
    (hasDerivAt_id s).const_sub T
  have h2 : HasDerivAt (fun u => κ (T - u)) ((-1 : ℝ) • deriv κ (T - s)) s :=
    HasDerivAt.scomp s ((hκ.differentiable (by decide)).differentiableAt.hasDerivAt) hsub
  have hi := h1.inner ℝ h2
  rw [hi.deriv, real_inner_smul_right]
  ring

private lemma deriv2_inner_sub {n : ℕ} {T : ℝ} {f κ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hκ : ContDiff ℝ 2 κ) (s : ℝ) :
    deriv (deriv (fun u => inner ℝ (f u) (κ (T - u)))) s =
      inner ℝ (deriv (deriv f) s) (κ (T - s)) -
        2 * inner ℝ (deriv f s) (deriv κ (T - s)) +
        inner ℝ (f s) (deriv (deriv κ) (T - s)) := by
  have heq : deriv (fun u => inner ℝ (f u) (κ (T - u))) =
      fun u => inner ℝ (deriv f u) (κ (T - u)) - inner ℝ (f u) (deriv κ (T - u)) := by
    ext u; exact deriv_inner_sub hf hκ u
  rw [heq]
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by decide)
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hdκ : ContDiff ℝ 1 (deriv κ) := (contDiff_succ_iff_deriv.mp hκ).2.2
  have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    (hdf.differentiable (by decide)).differentiableAt.hasDerivAt
  have hf_at : HasDerivAt f (deriv f s) s :=
    (hf1.differentiable (by decide)).differentiableAt.hasDerivAt
  have hsub : HasDerivAt (fun u => T - u) (-1) s :=
    (hasDerivAt_id s).const_sub T
  have hκ_at : HasDerivAt (fun u => κ (T - u)) ((-1 : ℝ) • deriv κ (T - s)) s :=
    HasDerivAt.scomp s ((hκ1.differentiable (by decide)).differentiableAt.hasDerivAt) hsub
  have hdκ_at : HasDerivAt (fun u => deriv κ (T - u)) ((-1 : ℝ) • deriv (deriv κ) (T - s)) s :=
    HasDerivAt.scomp s ((hdκ.differentiable (by decide)).differentiableAt.hasDerivAt) hsub
  have hi1 := hdf_at.inner ℝ hκ_at
  have hi2 := hf_at.inner ℝ hdκ_at
  have htot : HasDerivAt (fun u => inner ℝ (deriv f u) (κ (T - u)) - inner ℝ (f u) (deriv κ (T - u)))
      ((inner ℝ (deriv f s) ((-1 : ℝ) • deriv κ (T - s)) + inner ℝ (deriv (deriv f) s) (κ (T - s))) -
        (inner ℝ (f s) ((-1 : ℝ) • deriv (deriv κ) (T - s)) + inner ℝ (deriv f s) (deriv κ (T - s)))) s :=
    hi1.sub hi2
  rw [htot.deriv, real_inner_smul_right, real_inner_smul_right]
  ring

private lemma midpoint_c2_bound {a b K : ℝ} (hab : a ≤ b) (_hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hbound : ∀ s ∈ Set.Icc a b, |deriv (deriv g) s| ≤ K) :
    |(∫ s in a..b, g s) - (b - a) * g ((a + b) / 2)| ≤ K * (b - a) ^ 3 / 24 := by
  let m := (a + b) / 2
  have hm_mem : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by decide)
  have hdg : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hddg_cont : Continuous (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hdg).2.2.continuous
  have hdg_cont : Continuous (deriv g) := hdg.continuous
  have hg_cont : Continuous g := hg.continuous
  have h_d1 : ∀ u ∈ Set.Icc a b, |deriv g u - deriv g m| ≤ K * |u - m| := by
    intro u hu
    have hftc : ∫ v in m..u, deriv (deriv g) v = deriv g u - deriv g m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => (hdg.differentiable (by decide)).differentiableAt.hasDerivAt)
        (hddg_cont.intervalIntegrable m u)
    rw [← hftc]
    rcases le_total m u with hmu | hum
    · calc
        |∫ v in m..u, deriv (deriv g) v|
          ≤ ∫ v in m..u, |deriv (deriv g) v| := intervalIntegral.abs_integral_le_integral_abs hmu
        _ ≤ ∫ _ in m..u, K :=
          intervalIntegral.integral_mono_on hmu (hddg_cont.intervalIntegrable m u).abs
            intervalIntegrable_const
            (fun v hv => hbound v ⟨hm_mem.1.trans hv.1, hv.2.trans hu.2⟩)
        _ = K * (u - m) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = K * |u - m| := by rw [abs_of_nonneg (sub_nonneg.mpr hmu)]
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc
        |∫ v in u..m, deriv (deriv g) v|
          ≤ ∫ v in u..m, |deriv (deriv g) v| := intervalIntegral.abs_integral_le_integral_abs hum
        _ ≤ ∫ _ in u..m, K :=
          intervalIntegral.integral_mono_on hum (hddg_cont.intervalIntegrable u m).abs
            intervalIntegrable_const
            (fun v hv => hbound v ⟨hu.1.trans hv.1, hv.2.trans hm_mem.2⟩)
        _ = K * (m - u) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = K * |u - m| := by rw [abs_of_nonpos (sub_nonpos.mpr hum)]; ring
  let h : ℝ → ℝ := fun u => g u - g m - deriv g m * (u - m)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (deriv g u - deriv g m) u := by
    intro u
    have hg_at : HasDerivAt g (deriv g u) u :=
      (hg1.differentiable (by decide)).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun v => deriv g m * (v - m)) (deriv g m) u := by
      have h1 := HasDerivAt.mul (hasDerivAt_const u (deriv g m)) ((hasDerivAt_id u).sub (hasDerivAt_const u m))
      exact h1.congr_deriv (by ring)
    exact ((hg_at.sub (hasDerivAt_const u (g m))).sub hlin).congr_deriv (by ring)
  have hh_bound : ∀ s ∈ Set.Icc a b, |h s| ≤ (K / 2) * (s - m) ^ 2 := by
    intro s hs
    have hftc : ∫ u in m..s, (deriv g u - deriv g m) = h s - h m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh_deriv u)
        ((by continuity : Continuous (fun u => deriv g u - deriv g m)).intervalIntegrable m s)
    have hhm0 : h m = 0 := by dsimp [h]; ring
    rw [hhm0, sub_zero] at hftc
    rw [← hftc]
    rcases le_total m s with hms | hsm
    · have hint_abs : IntervalIntegrable (fun u => |deriv g u - deriv g m|) volume m s :=
        ((by continuity : Continuous (fun u => deriv g u - deriv g m)).intervalIntegrable m s).abs
      have hint_rhs : IntervalIntegrable (fun u => K * (u - m)) volume m s :=
        (by continuity : Continuous (fun u => K * (u - m))).intervalIntegrable m s
      calc
        |∫ u in m..s, (deriv g u - deriv g m)|
          ≤ ∫ u in m..s, |deriv g u - deriv g m| := intervalIntegral.abs_integral_le_integral_abs hms
        _ ≤ ∫ u in m..s, K * (u - m) := by
          refine intervalIntegral.integral_mono_on hms hint_abs hint_rhs ?_
          intro u hu
          have hu_ab : u ∈ Set.Icc a b := ⟨hm_mem.1.trans hu.1, hu.2.trans hs.2⟩
          calc |deriv g u - deriv g m| ≤ K * |u - m| := h_d1 u hu_ab
            _ = K * (u - m) := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        _ = (K / 2) * (s - m) ^ 2 := by
          have hftc2 : ∫ u in m..s, K * (u - m) = (K / 2) * (s - m) ^ 2 - (K / 2) * (m - m) ^ 2 := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun v => (K / 2) * (v - m) ^ 2) (fun u _ => ?_) hint_rhs
            have hp := HasDerivAt.mul (hasDerivAt_const u (K / 2))
              (((hasDerivAt_id u).sub (hasDerivAt_const u m)).pow 2)
            exact hp.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
          rw [hftc2]; ring
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hint_abs : IntervalIntegrable (fun u => |deriv g u - deriv g m|) volume s m :=
        ((by continuity : Continuous (fun u => deriv g u - deriv g m)).intervalIntegrable s m).abs
      have hint_rhs : IntervalIntegrable (fun u => K * (m - u)) volume s m :=
        (by continuity : Continuous (fun u => K * (m - u))).intervalIntegrable s m
      calc
        |∫ u in s..m, (deriv g u - deriv g m)|
          ≤ ∫ u in s..m, |deriv g u - deriv g m| := intervalIntegral.abs_integral_le_integral_abs hsm
        _ ≤ ∫ u in s..m, K * (m - u) := by
          refine intervalIntegral.integral_mono_on hsm hint_abs hint_rhs ?_
          intro u hu
          have hu_ab : u ∈ Set.Icc a b := ⟨hs.1.trans hu.1, hu.2.trans hm_mem.2⟩
          calc |deriv g u - deriv g m| ≤ K * |u - m| := h_d1 u hu_ab
            _ = K * (m - u) := by rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; ring
        _ = (K / 2) * (s - m) ^ 2 := by
          have hftc2 : ∫ u in s..m, K * (m - u) =
              (-(K / 2) * (m - m) ^ 2) - (-(K / 2) * (m - s) ^ 2) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun v => -(K / 2) * (m - v) ^ 2) (fun u _ => ?_) hint_rhs
            have hp := HasDerivAt.mul (hasDerivAt_const u (-(K / 2)))
              (((hasDerivAt_const u m).sub (hasDerivAt_id u)).pow 2)
            exact hp.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
          rw [hftc2]; ring
  have hlin_int : ∫ s in a..b, (g m + deriv g m * (s - m)) = (b - a) * g m := by
    have hftc : ∫ s in a..b, (g m + deriv g m * (s - m)) =
        (g m * b + (deriv g m / 2) * (b - m) ^ 2) - (g m * a + (deriv g m / 2) * (a - m) ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => g m * v + (deriv g m / 2) * (v - m) ^ 2) (fun s _ => ?_)
        ((by continuity : Continuous (fun s => g m + deriv g m * (s - m))).intervalIntegrable a b)
      have hd1 := HasDerivAt.mul (hasDerivAt_const s (g m)) (hasDerivAt_id s)
      have hd2 := HasDerivAt.mul (hasDerivAt_const s (deriv g m / 2))
        (((hasDerivAt_id s).sub (hasDerivAt_const s m)).pow 2)
      exact (hd1.add hd2).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    rw [hftc]
    dsimp [m]
    ring
  have hsq_int : ∫ s in a..b, (K / 2) * (s - m) ^ 2 = K * (b - a) ^ 3 / 24 := by
    have hftc : ∫ s in a..b, (K / 2) * (s - m) ^ 2 =
        (K / 6) * (b - m) ^ 3 - (K / 6) * (a - m) ^ 3 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => (K / 6) * (v - m) ^ 3) (fun s _ => ?_)
        ((by continuity : Continuous (fun s => (K / 2) * (s - m) ^ 2)).intervalIntegrable a b)
      have hd := HasDerivAt.mul (hasDerivAt_const s (K / 6))
        (((hasDerivAt_id s).sub (hasDerivAt_const s m)).pow 3)
      exact hd.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    rw [hftc]
    dsimp [m]
    ring
  have hh_cont : Continuous h := by dsimp [h]; continuity
  have heq : (∫ s in a..b, g s) - (b - a) * g m = ∫ s in a..b, h s := by
    rw [← hlin_int, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable a b)
      ((by continuity : Continuous (fun s => g m + deriv g m * (s - m))).intervalIntegrable a b)]
    refine intervalIntegral.integral_congr ?_
    intro s _
    dsimp [h]; ring
  rw [heq]
  calc
    |∫ s in a..b, h s| ≤ ∫ s in a..b, |h s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, (K / 2) * (s - m) ^ 2 :=
      intervalIntegral.integral_mono_on hab (hh_cont.intervalIntegrable a b).abs
        ((by continuity : Continuous (fun s => (K / 2) * (s - m) ^ 2)).intervalIntegrable a b) hh_bound
    _ = K * (b - a) ^ 3 / 24 := hsq_int

private lemma part3 (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n)) (M₁ M₂ : ℝ)
    (hT : 0 < T) (hκ : ContDiff ℝ 2 κ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
      0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / Real.sqrt ε) ∧
      (∀ ε : ℝ, 0 < ε →
        (∀ m : Fin (N ε), t ε m ∈ Set.Icc 0 T) ∧
        Monotone (t ε) ∧
        ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ 2 f →
          (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) →
          (∀ s ∈ Set.Icc 0 T, ‖deriv f s‖ ≤ M₁) →
          (∀ s ∈ Set.Icc 0 T, ‖deriv (deriv f) s‖ ≤ M₂) →
          |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
            ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T - t ε m))| < ε) := by
  have hdκ : ContDiff ℝ 1 (deriv κ) := (contDiff_succ_iff_deriv.mp hκ).2.2
  have hddκ_cont : Continuous (deriv (deriv κ)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hdκ).2.2.continuous
  obtain ⟨k0, hk0⟩ := (isCompact_Icc.image_of_continuousOn hκ.continuous.continuousOn.norm).bddAbove
  obtain ⟨k1, hk1⟩ := (isCompact_Icc.image_of_continuousOn hdκ.continuous.continuousOn.norm).bddAbove
  obtain ⟨k2, hk2⟩ := (isCompact_Icc.image_of_continuousOn hddκ_cont.continuousOn.norm).bddAbove
  let K₀ : ℝ := max k0 0
  let K₁ : ℝ := max k1 0
  let K₂ : ℝ := max k2 0
  have hK₀ : ∀ s ∈ Set.Icc 0 T, ‖κ s‖ ≤ K₀ := fun s hs => (hk0 ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hK₁ : ∀ s ∈ Set.Icc 0 T, ‖deriv κ s‖ ≤ K₁ := fun s hs => (hk1 ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hK₂ : ∀ s ∈ Set.Icc 0 T, ‖deriv (deriv κ) s‖ ≤ K₂ := fun s hs => (hk2 ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let K : ℝ := M₂ * K₀ + 2 * M₁ * K₁ + K₂ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ K₀ := le_max_right _ _
    have : 0 ≤ K₁ := le_max_right _ _
    have : 0 ≤ K₂ := le_max_right _ _
    positivity
  let N : ℝ → ℕ := fun ε => Nat.ceil (Real.sqrt (T ^ 3 * K / (24 * ε))) + 1
  let t : ∀ ε : ℝ, Fin (N ε) → ℝ := fun ε m => ((m : ℝ) + 1 / 2) * T / (N ε : ℝ)
  let w : ∀ ε : ℝ, Fin (N ε) → ℝ := fun ε _ => T / (N ε : ℝ)
  let C : ℝ := Real.sqrt (T ^ 3 * K / 24) + 2
  refine ⟨N, t, w, C, by positivity, ?_, ?_⟩
  · intro ε hε hε1
    have hceil : (Nat.ceil (Real.sqrt (T ^ 3 * K / (24 * ε))) : ℝ) <
        Real.sqrt (T ^ 3 * K / (24 * ε)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hN_le : (N ε : ℝ) ≤ Real.sqrt (T ^ 3 * K / (24 * ε)) + 2 := by
      dsimp [N]; push_cast; linarith
    have hsplit_sqrt : Real.sqrt (T ^ 3 * K / (24 * ε)) =
        Real.sqrt (T ^ 3 * K / 24) / Real.sqrt ε := by
      rw [show T ^ 3 * K / (24 * ε) = (T ^ 3 * K / 24) / ε by ring,
        Real.sqrt_div (by positivity)]
    have h1_le : 1 ≤ 1 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε), one_mul]
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    rw [hsplit_sqrt] at hN_le
    calc
      (N ε : ℝ) ≤ Real.sqrt (T ^ 3 * K / 24) / Real.sqrt ε + 2 := hN_le
      _ ≤ Real.sqrt (T ^ 3 * K / 24) / Real.sqrt ε + 2 * (1 / Real.sqrt ε) := by linarith
      _ = C / Real.sqrt ε := by dsimp [C]; ring
  · intro ε hε
    have hN_pos : 0 < N ε := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N ε : ℝ) := Nat.cast_pos.mpr hN_pos
    refine ⟨?_, ?_, ?_⟩
    · intro m
      dsimp [t]
      constructor
      · positivity
      · rw [div_le_iff₀ hN_real]
        have hm : (m : ℝ) + 1 / 2 ≤ (N ε : ℝ) := by
          have h1 : ((m : ℕ) + 1 : ℕ) ≤ N ε := m.isLt
          have h2 : (m : ℝ) + 1 ≤ (N ε : ℝ) := by exact_mod_cast h1
          linarith
        linarith [mul_le_mul_of_nonneg_right hm hT.le]
    · intro m₁ m₂ hm
      dsimp [t]
      have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
      gcongr
    · intro f hf hf0 hf1 hf2
      let g : ℝ → ℝ := fun s => inner ℝ (f s) (κ (T - s))
      have hg : ContDiff ℝ 2 g := inner_contDiff_sub hf hκ
      have hg_int : IntervalIntegrable g volume 0 T := hg.continuous.intervalIntegrable 0 T
      have hddg_bound : ∀ s ∈ Set.Icc 0 T, |deriv (deriv g) s| ≤ K := by
        intro s hs
        have hTs : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
        have heq := deriv2_inner_sub (T := T) hf hκ s
        dsimp [g]
        rw [heq]
        calc
          |inner ℝ (deriv (deriv f) s) (κ (T - s)) -
              2 * inner ℝ (deriv f s) (deriv κ (T - s)) +
              inner ℝ (f s) (deriv (deriv κ) (T - s))|
            ≤ |inner ℝ (deriv (deriv f) s) (κ (T - s)) -
                2 * inner ℝ (deriv f s) (deriv κ (T - s))| +
              |inner ℝ (f s) (deriv (deriv κ) (T - s))| := abs_add_le _ _
          _ ≤ |inner ℝ (deriv (deriv f) s) (κ (T - s))| +
              |2 * inner ℝ (deriv f s) (deriv κ (T - s))| +
              |inner ℝ (f s) (deriv (deriv κ) (T - s))| := by
                gcongr; exact abs_sub _ _
          _ ≤ ‖deriv (deriv f) s‖ * ‖κ (T - s)‖ +
              2 * (‖deriv f s‖ * ‖deriv κ (T - s)‖) +
              ‖f s‖ * ‖deriv (deriv κ) (T - s)‖ := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact add_le_add (add_le_add (abs_real_inner_le_norm _ _)
                  (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)))
                  (abs_real_inner_le_norm _ _)
          _ ≤ M₂ * K₀ + 2 * (M₁ * K₁) + 1 * K₂ := by
                gcongr
                · exact hf2 s hs
                · exact hK₀ (T - s) hTs
                · exact hf1 s hs
                · exact hK₁ (T - s) hTs
                · exact hf0 s hs
                · exact hK₂ (T - s) hTs
          _ ≤ K := by dsimp [K]; linarith
      have hsplit := grid_sum_integral (N ε) hN_pos g hg_int
      rw [← hsplit, ← Finset.sum_sub_distrib]
      have hterm : ∀ m : Fin (N ε),
          |(∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ), g s) -
              w ε m * g (t ε m)| ≤ K * (T / (N ε : ℝ)) ^ 3 / 24 := by
        intro m
        let a := ((m : ℕ) : ℝ) * T / (N ε : ℝ)
        let b := (((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ)
        have hab : a ≤ b := grid_mono hT.le (N ε) (Nat.le_succ _)
        have hba : b - a = T / (N ε : ℝ) := by dsimp [a, b]; push_cast; ring
        have hmid_eq : (a + b) / 2 = t ε m := by dsimp [a, b, t]; push_cast; ring
        have hbound_m : ∀ s ∈ Set.Icc a b, |deriv (deriv g) s| ≤ K := by
          intro s hs
          have h0 : 0 ≤ a := by dsimp [a]; positivity
          have h1 : b ≤ T := by
            dsimp [b]; rw [div_le_iff₀ hN_real]
            linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m.isLt) hT.le]
          exact hddg_bound s ⟨h0.trans hs.1, hs.2.trans h1⟩
        have hbnd := midpoint_c2_bound hab hK_pos.le hg hbound_m
        rw [hba, hmid_eq] at hbnd
        exact hbnd
      calc
        |∑ m : Fin (N ε), ((∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ), g s) -
            w ε m * g (t ε m))|
          ≤ ∑ m : Fin (N ε), |(∫ s in ((m : ℕ) : ℝ) * T / (N ε : ℝ)..(((m : ℕ) + 1 : ℕ) : ℝ) * T / (N ε : ℝ), g s) -
              w ε m * g (t ε m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (N ε), (K * (T / (N ε : ℝ)) ^ 3 / 24) :=
          Finset.sum_le_sum (fun m _ => hterm m)
        _ = T ^ 3 * K / (24 * (N ε : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_real.ne']
        _ < ε := by
          have hN_gt : Real.sqrt (T ^ 3 * K / (24 * ε)) < (N ε : ℝ) := by
            have h1 : Real.sqrt (T ^ 3 * K / (24 * ε)) ≤ Nat.ceil (Real.sqrt (T ^ 3 * K / (24 * ε))) :=
              Nat.le_ceil _
            dsimp [N]; push_cast; linarith
          have hsq : T ^ 3 * K / (24 * ε) < (N ε : ℝ) ^ 2 := by
            calc T ^ 3 * K / (24 * ε)
                = (Real.sqrt (T ^ 3 * K / (24 * ε))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
              _ < (N ε : ℝ) ^ 2 := by
                gcongr
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hsq
          nlinarith

end Part3

end OMA.P_mo_437251

theorem OMA.solution : type_of% @OMA.S_mo_437251.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T n κ hT hκ_cont hκ_nz
    exact OMA.P_mo_437251.part1 T n κ hT hκ_cont hκ_nz
  · intro T n κ Lκ M hT hκ_lip hM
    exact OMA.P_mo_437251.part2 T n κ Lκ M hT hκ_lip hM
  · intro T n κ M₁ M₂ hT hκ hM₁ hM₂
    exact OMA.P_mo_437251.part3 T n κ M₁ M₂ hT hκ hM₁ hM₂
