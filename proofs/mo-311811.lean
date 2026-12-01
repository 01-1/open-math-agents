import OMAStatements.S_mo_311811

open Set MeasureTheory Metric OMA.S_mo_311811
open scoped ContDiff Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_311811.main := by
  intro n u v hv hb
  set g : Lp (Ambient n) 2 (ballMeasure n) := u.weakGrad - affineGrad u
  set w : Lp (Ambient n) 2 (ballMeasure n) := g - v.weakGrad
  have hclosed : IsClosed
      {p : Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n) |
        ⟪v.weakGrad, p.2⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have hsub : testPairs n ⊆
      {p : Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n) |
        ⟪v.weakGrad, p.2⟫ = 0} := by
    rintro p ⟨φ, hφ, _, hgrad⟩
    change ⟪v.weakGrad, p.2⟫ = 0
    rw [L2.inner_def]
    calc
      ∫ x, ⟪v.weakGrad x, p.2 x⟫ ∂ballMeasure n
          = ∫ x, ⟪v.weakGrad x, gradient φ x⟫ ∂ballMeasure n := by
            refine integral_congr_ae ?_
            filter_upwards [hgrad] with x hx
            rw [hx]
      _ = 0 := hv φ hφ
  have horth : ⟪v.weakGrad, w⟫ = 0 :=
    closure_minimal hsub hclosed hb
  have hnorm_le : ‖v.weakGrad‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have hg : g = v.weakGrad + w := by
      simp [w]
    rw [hg, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖w‖]
  have hv_eq : ‖v.weakGrad‖ ^ 2 = ∫ x, ‖v.weakGrad x‖ ^ 2 ∂ballMeasure n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with x
    exact real_inner_self_eq_norm_sq (v.weakGrad x)
  have hg_eq : ‖g‖ ^ 2 = ∫ x, ‖u.weakGrad x - meanGrad u‖ ^ 2 ∂ballMeasure n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    have hsub_ae := Lp.coeFn_sub u.weakGrad (affineGrad u)
    have haff_ae := MemLp.coeFn_toLp (memLp_const (μ := ballMeasure n) (p := 2) (meanGrad u))
    filter_upwards [hsub_ae, haff_ae] with x hx1 hx2
    rw [real_inner_self_eq_norm_sq]
    change ‖(u.weakGrad - affineGrad u) x‖ ^ 2 = _
    rw [hx1, Pi.sub_apply]
    change ‖u.weakGrad x - (affineGrad u) x‖ ^ 2 = _
    rw [affineGrad, hx2]
  linarith
