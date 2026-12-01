import OMAStatements.S_mo_47918

open OMA.S_mo_47918
open scoped BigOperators RealInnerProductSpace

private theorem abs_sq_sub_le (a b d : ℝ) (h : |a - b| ≤ d) :
    |a^2 - b^2| ≤ d * (|a| + |b|) := by
  calc
    |a^2 - b^2| = |(a - b) * (a + b)| := by
      congr 1
      ring
    _ = |a - b| * |a + b| := abs_mul _ _
    _ ≤ d * (|a| + |b|) :=
      mul_le_mul h (abs_add_le a b) (abs_nonneg _) ((abs_nonneg _).trans h)

section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem bounded_minimizer [ProperSpace E] (p : ι → E) (r : ℝ) (i₀ : ι)
    (c₀ : E) :
    ∃ c : E, dist c (p i₀) ≤ r + Real.sqrt (radialCost p r c₀) ∧
      ∀ x : E, radialCost p r c ≤ radialCost p r x := by
  let R := r + Real.sqrt (radialCost p r c₀)
  have confine (x : E) (hx : radialCost p r x ≤ radialCost p r c₀) :
      x ∈ Metric.closedBall (p i₀) R := by
    have hs : (dist (p i₀) x - r)^2 ≤ radialCost p r x :=
      Finset.single_le_sum (f := fun i => (dist (p i) x - r)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    have hnon := (sq_nonneg (dist (p i₀) x - r)).trans (hs.trans hx)
    have h : |dist (p i₀) x - r| ≤ Real.sqrt (radialCost p r c₀) := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      simpa only [sq_abs, Real.sq_sqrt hnon] using hs.trans hx
    rw [Metric.mem_closedBall, dist_comm x]
    have := (le_abs_self (dist (p i₀) x - r)).trans h
    dsimp [R]
    linarith
  have hc : Continuous (radialCost p r) := by
    unfold radialCost
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_const.dist continuous_id).sub continuous_const).pow 2)
  have h₀ := confine c₀ le_rfl
  obtain ⟨c, hcR, hmin⟩ :=
    (isCompact_closedBall (p i₀) R).exists_isMinOn ⟨c₀,h₀⟩ hc.continuousOn
  refine ⟨c, hcR, fun x => ?_⟩
  by_cases hx : radialCost p r x ≤ radialCost p r c₀
  · exact hmin (confine x hx)
  · exact (hmin h₀).trans (le_of_not_ge hx)

omit [InnerProductSpace ℝ E] in
private theorem loss_bound (p : ι → E) (r : ℝ) (x y : E) :
    |radialCost p r x - radialCost p r y| ≤
      dist x y * (∑ i, (|dist (p i) x - r| + |dist (p i) y - r|)) := by
  rw [radialCost, radialCost, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply abs_sq_sub_le
  rw [dist_comm (p i) x, dist_comm (p i) y]
  convert abs_dist_sub_le x y (p i) using 1
  congr 1
  ring

private theorem min_over_directions (p : ι → E) (r : ℝ) (c u₀ : E)
    (hr : 0 ≤ r) (hu₀ : ‖u₀‖ = 1) :
    ∃ u : ι → E, (∀ i, ‖u i‖ = 1) ∧
      directionCost p u r c = radialCost p r c ∧
      ∀ v : ι → E, (∀ i, ‖v i‖ = 1) → radialCost p r c ≤ directionCost p v r c := by
  classical
  let u (i : ι) := if p i = c then u₀ else ‖p i - c‖⁻¹ • (p i - c)
  have hu (i : ι) : ‖u i‖ = 1 := by
    by_cases h : p i = c
    · simpa only [u, if_pos h] using hu₀
    · have hnorm : ‖p i - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
      simp [u, h, norm_smul, inv_mul_cancel₀ hnorm]
  refine ⟨u, hu, ?_, ?_⟩
  · unfold directionCost radialCost
    apply Finset.sum_congr rfl
    intro i _
    have hv : ‖p i - c‖ • u i = p i - c := by
      by_cases h : p i = c
      · simp [u, h]
      · simp [u, h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
    have h : p i - (c + r • u i) = (‖p i - c‖ - r) • u i := by
      rw [sub_smul, hv]
      abel
    rw [h, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, dist_eq_norm]
  · intro v hv
    unfold directionCost radialCost
    apply Finset.sum_le_sum
    intro i _
    have hh := abs_dist_sub_le (p i) (c + r • v i) c
    have hnorm : dist (c + r • v i) c = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr]
    rw [hnorm, dist_eq_norm (p i) (c + r • v i)] at hh
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hh

private theorem direction_variance [Nonempty ι] (p u : ι → E) (r : ℝ) (c : E) :
    directionCost p u r c = directionCost p u r (centerFor p u r) +
      (Fintype.card ι : ℝ) * ‖c - centerFor p u r‖^2 := by
  let n : ℝ := Fintype.card ι
  let m := centerFor p u r
  let a (i : ι) := p i - (m + r • u i)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : n • m = ∑ i, (p i - r • u i) := by
    dsimp [m, centerFor]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have ha : ∑ i, a i = 0 := by
    have h (i : ι) : a i = (p i - r • u i) - m := by dsimp [a]; abel
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ (Fintype.card ι) m, hm, Finset.sum_sub_distrib, sub_self]
  have h (i : ι) : p i - (c + r • u i) = a i + (m - c) := by
    dsimp [a]
    abel
  change (∑ i, ‖p i - (c + r • u i)‖^2) =
    (∑ i, ‖a i‖^2) + n * ‖c - m‖^2
  simp_rw [h, norm_add_sq_real, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← sum_inner (𝕜 := ℝ), ha, inner_zero_left, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_sub_rev m c]

end

theorem OMA.solution : type_of% @OMA.S_mo_47918.main := by
  intro ι E _ _ _ _ _ p r i₀ c₀ u₀ hr hu₀
  exact ⟨bounded_minimizer p r i₀ c₀, loss_bound p r,
    fun c => min_over_directions p r c u₀ hr hu₀, fun u c => direction_variance p u r c⟩
