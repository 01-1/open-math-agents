import OMAStatements.S_mo_272391
import Mathlib

namespace OMA.P_mo_272391

open Set Filter Topology OMA.S_mo_272391

/-- The zero set of the height function. -/
def T : Set ℝ := insert 2 (insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)))

lemma T_closed : IsClosed T :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.insert 2).isClosed

lemma T_countable : T.Countable :=
  ((countable_range _).insert 0).insert 2

lemma T_nonempty : T.Nonempty := ⟨2, mem_insert _ _⟩

noncomputable def g (t : ℝ) : ℝ := Metric.infDist t T

/-- The tent added on the return path. -/
noncomputable def h (t : ℝ) : ℝ := max 0 (min (t - 1) (2 - t))

noncomputable def γ (t : ℝ) : ℂ :=
  ((1 - |1 - t| : ℝ) : ℂ) + ((g t + h t : ℝ) : ℂ) * Complex.I

lemma g_zero {t : ℝ} (ht : t ∈ T) : g t = 0 := Metric.infDist_zero_of_mem ht

lemma g_nonneg (t : ℝ) : 0 ≤ g t := Metric.infDist_nonneg

lemma h_nonneg (t : ℝ) : 0 ≤ h t := le_max_left _ _

lemma h_zero {t : ℝ} (ht : t ≤ 1) : h t = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

lemma mem_T_of_g {t : ℝ} (hg : g t = 0) : t ∈ T := by
  rw [← T_closed.closure_eq, Metric.mem_closure_iff_infDist_zero T_nonempty]
  exact hg

lemma γ_lip : LipschitzWith 3 γ := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm]
  have h1 : γ s - γ t = (((1 - |1 - s|) - (1 - |1 - t|) : ℝ) : ℂ) +
      (((g s + h s) - (g t + h t) : ℝ) : ℂ) * Complex.I := by
    simp only [γ]; push_cast; ring
  rw [h1]
  have hg : |g s - g t| ≤ dist s t := by
    have := (Metric.lipschitz_infDist_pt T).dist_le_mul s t
    rw [Real.dist_eq] at this
    simpa [g] using this
  have hh : |h s - h t| ≤ dist s t := by
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq ?_) (le_of_eq ?_))
    · ring_nf
    · rw [show 2 - s - (2 - t) = -(s - t) by ring, abs_neg]
  have hre : |(1 - |1 - s|) - (1 - |1 - t|)| ≤ dist s t := by
    rw [Real.dist_eq]
    have := abs_abs_sub_abs_le (1 - t) (1 - s)
    rw [show (1 - |1 - s|) - (1 - |1 - t|) = |1 - t| - |1 - s| by ring]
    calc |(|1 - t| - |1 - s|)| ≤ |(1 - t) - (1 - s)| := this
      _ = |s - t| := by rw [show (1 - t) - (1 - s) = s - t by ring]
  have him : |(g s + h s) - (g t + h t)| ≤ |g s - g t| + |h s - h t| := by
    rw [show (g s + h s) - (g t + h t) = (g s - g t) + (h s - h t) by ring]
    exact abs_add_le _ _
  calc ‖(((1 - |1 - s|) - (1 - |1 - t|) : ℝ) : ℂ) +
        (((g s + h s) - (g t + h t) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((1 - |1 - s|) - (1 - |1 - t|) : ℝ) : ℂ)‖ +
        ‖(((g s + h s) - (g t + h t) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(1 - |1 - s|) - (1 - |1 - t|)| + |(g s + h s) - (g t + h t)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((3 : NNReal) : ℝ) * dist s t := by push_cast; linarith

lemma re_γ (t : ℝ) : (γ t).re = 1 - |1 - t| := by simp [γ]

lemma im_γ (t : ℝ) : (γ t).im = g t + h t := by simp [γ]

/-- Over the abscissa `s ∈ (0, 1)`, the return path is strictly above the out path. -/
lemma no_cross {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht1 : 1 < t) (ht2 : t < 2)
    (hsum : s + t = 2) : g s + h s < g t + h t := by
  have h1T : (1 : ℝ) ∈ T := mem_insert_of_mem _ (mem_insert_of_mem _ ⟨0, by norm_num⟩)
  have h0T : (0 : ℝ) ∈ T := mem_insert_of_mem _ (mem_insert _ _)
  have hgs0 : g s ≤ s := by
    have := Metric.infDist_le_dist_of_mem (x := s) h0T
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0] at this
    exact this
  have hgs1 : g s ≤ 1 - s := by
    have := Metric.infDist_le_dist_of_mem (x := s) h1T
    rw [Real.dist_eq, abs_of_neg (by linarith)] at this
    simp only [g]
    linarith
  have htT : t ∉ T := by
    rintro (h2 | h0 | ⟨n, hn⟩)
    · linarith
    · linarith
    · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      simp only at hn
      linarith
  have hgt : 0 < g t := (T_closed.notMem_iff_infDist_pos T_nonempty).mp htT
  have hht : h t = min (t - 1) (2 - t) := max_eq_right (le_min (by linarith) (by linarith))
  have hle : g s ≤ h t := by
    rw [hht]
    exact le_min (by linarith) (by linarith)
  rw [h_zero hs1.le]
  linarith

lemma γ_inj : InjOn γ (Ico 0 2) := by
  intro s hs t ht hst
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  rw [re_γ, re_γ] at hre
  rw [im_γ, im_γ] at him
  have habs : |1 - s| = |1 - t| := by linarith
  rcases abs_eq_abs.mp habs with h1 | h1
  · linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := no_cross hs.1 (by linarith) (by linarith) ht.2 (by linarith)
      linarith
    · have := no_cross ht.1 (by linarith) (by linarith) hs.2 (by linarith)
      linarith

theorem solution_aux : ∃ (γ : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn γ (Icc a b) ∧
    γ a = γ b ∧ InjOn γ (Ico a b) ∧ eVariationOn γ (Icc a b) ≠ ⊤ ∧ ∃ P : ℂ, P ∉ γ '' Icc a b ∧
    ∃ v : ℂ, v ≠ 0 ∧ (isolatedHits (γ '' Icc a b) (ray P v)).Infinite := by
  have h0T : (0 : ℝ) ∈ T := mem_insert_of_mem _ (mem_insert _ _)
  have h2T : (2 : ℝ) ∈ T := mem_insert _ _
  refine ⟨γ, 0, 2, by norm_num, γ_lip.continuous.continuousOn, ?_, γ_inj, ?_, -1, ?_, 1,
    one_ne_zero, ?_⟩
  · apply Complex.ext
    · rw [re_γ, re_γ]; norm_num
    · rw [im_γ, im_γ, g_zero h0T, g_zero h2T, h_zero (by norm_num)]
      simp [h]
  · have hl := (γ_lip.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := id) (s := Icc (0 : ℝ) 2) (mapsTo_univ _ _)
    have hm : eVariationOn (id : ℝ → ℝ) (Icc 0 2) ≤ ENNReal.ofReal (2 - 0) := by
      have := (monotone_id (α := ℝ)).monotoneOn (Icc (0 : ℝ) 2) |>.eVariationOn_eq
        (a := 0) (b := 2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      rw [inter_self] at this
      exact this.le
    apply ne_top_of_le_ne_top _ hl
    apply ne_top_of_le_ne_top _ (mul_le_mul_right hm _)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  · rintro ⟨t, ht, hte⟩
    have := congrArg Complex.re hte
    rw [re_γ] at this
    have : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    norm_num at *
    linarith
  · -- all points of the curve on the real line come from the countable set T
    have hsub : γ '' Icc 0 2 ∩ ray (-1) 1 ⊆ (fun t : ℝ => ((1 - |1 - t| : ℝ) : ℂ)) '' T := by
      rintro w ⟨⟨t, ht, rfl⟩, s, hs, hw⟩
      have him : g t + h t = 0 := by
        have := congrArg Complex.im hw
        rw [im_γ] at this
        simpa using this
      have hg0 : g t = 0 := le_antisymm (by linarith [h_nonneg t]) (g_nonneg t)
      refine ⟨t, mem_T_of_g hg0, ?_⟩
      apply Complex.ext
      · simp [re_γ]
      · rw [im_γ, him]; simp
    have hcount : (γ '' Icc 0 2 ∩ ray (-1) 1).Countable :=
      (T_countable.image _).mono hsub
    let f : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have finj : Function.Injective f := by
      intro m n hmn
      have h1 : (1 / ((m : ℝ) + 1) : ℝ) = 1 / ((n : ℝ) + 1) := Complex.ofReal_injective hmn
      have h2 : ((m : ℝ) + 1) = (n : ℝ) + 1 := by
        rw [div_eq_div_iff (by positivity) (by positivity)] at h1
        linarith
      exact_mod_cast (by linarith : (m : ℝ) = n)
    apply Set.infinite_of_injective_forall_mem finj
    intro n
    have hu0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hu1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have huT : 1 / ((n : ℝ) + 1) ∈ T := mem_insert_of_mem _ (mem_insert_of_mem _ ⟨n, rfl⟩)
    refine ⟨⟨⟨1 / ((n : ℝ) + 1), ⟨hu0.le, by linarith⟩, ?_⟩, 1 + 1 / ((n : ℝ) + 1), by positivity,
      ?_⟩, ?_⟩
    · apply Complex.ext
      · rw [re_γ]
        simp only [f, Complex.ofReal_re]
        rw [abs_of_nonneg (by linarith)]
        ring
      · rw [im_γ, g_zero huT, h_zero hu1]
        simp [f]
    · simp only [f]
      push_cast
      ring
    · rintro ⟨x, y, hxy, -, hseg⟩
      have hc : (segment ℝ x y).Countable := hcount.mono hseg
      rw [segment_eq_image'] at hc
      have hinj : Function.Injective (fun θ : ℝ => x + θ • (y - x)) := by
        intro a b hab
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have : a • (y - x) = b • (y - x) := add_left_cancel hab
        exact smul_left_injective ℝ hyx this
      have hI : (Icc (0 : ℝ) 1).Countable := by
        have := hc.preimage hinj
        exact this.mono (fun θ hθ => Set.mem_preimage.mpr (Set.mem_image_of_mem _ hθ))
      have := hI.measure_zero MeasureTheory.volume
      rw [Real.volume_Icc] at this
      norm_num at this

end OMA.P_mo_272391

theorem OMA.solution : type_of% @OMA.S_mo_272391.main := OMA.P_mo_272391.solution_aux
