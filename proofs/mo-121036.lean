import OMAStatements.S_mo_121036
import Mathlib

open Set Filter Function TopologicalSpace MeasureTheory
open scoped ENNReal Topology
open ContinuousLinearMap InnerProductSpace Module.End

namespace OMA.P_mo_121036

section CompactModel

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem ae_hits (hErg : Ergodic T μ) {E : Set X}
    (hE : MeasurableSet E) (hpos : 0 < μ E) :
    ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ E := by
  let A := ⋃ n : ℕ, T^[n] ⁻¹' E
  have hA : MeasurableSet A :=
    MeasurableSet.iUnion fun n => hE.preimage (hErg.toMeasurePreserving.iterate n).measurable
  have hpre : T ⁻¹' A ⊆ A := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  have hEA : E ⊆ A := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  rcases hErg.ae_empty_or_univ_of_preimage_ae_le hA.nullMeasurableSet
      (Filter.Eventually.of_forall hpre) with ha | ha
  · exact False.elim (hpos.ne' (measure_mono_null hEA (ae_eq_empty.mp ha)))
  · filter_upwards [ae_eq_univ.mp ha] with x hx
    exact Set.mem_iUnion.mp hx

private theorem isometry_iterate {Y : Type*} [PseudoEMetricSpace Y] {f : Y → Y}
    (h : Isometry f) (n : ℕ) : Isometry f^[n] := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => rw [Function.iterate_succ']; exact h.comp ih

omit [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem measure_iterate_ball (hT : Isometry T) (hmp : MeasurePreserving T μ μ)
    (n : ℕ) (x : X) (r : ℝ) :
    μ (Metric.ball (T^[n] x) r) = μ (Metric.ball x r) := by
  rw [← (hmp.iterate n).measure_preimage (Metric.isOpen_ball.measurableSet.nullMeasurableSet),
    (isometry_iterate hT n).preimage_ball]

omit [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem mapsTo_support (hT : Isometry T) (hmp : MeasurePreserving T μ μ) :
    Set.MapsTo T μ.support μ.support := by
  intro x hx
  refine Metric.nhds_basis_ball.mem_measureSupport.mpr fun r hr => ?_
  have h := measure_iterate_ball hT hmp 1 x r
  rw [Function.iterate_one] at h
  rw [h]
  exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)

private theorem ae_dense_in_support (hT : Isometry T) (hErg : Ergodic T μ) :
    ∀ᵐ x ∂μ, x ∈ μ.support ∧ closure (Set.range fun n : ℕ => T^[n] x) = μ.support := by
  have hbasis := isBasis_countableBasis X
  have hhit : ∀ᵐ x ∂μ, ∀ U : countableBasis X, 0 < μ U → ∃ n : ℕ, T^[n] x ∈ (U : Set X) := by
    refine ae_all_iff.2 fun U => ?_
    by_cases h : 0 < μ U
    · exact (ae_hits hErg (hbasis.isOpen U.property).measurableSet h).mono
        fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hU => (h hU).elim
  filter_upwards [μ.support_mem_ae, hhit] with x hx hxhit
  refine ⟨hx, subset_antisymm (closure_minimal ?_ Measure.isClosed_support) ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (mapsTo_support hT hErg.toMeasurePreserving).iterate n hx
  · intro y hy
    refine hbasis.mem_closure_iff.2 fun U hU hyU => ?_
    have hpos := (Measure.mem_support_iff_forall y).mp hy U ((hbasis.isOpen hU).mem_nhds hyU)
    obtain ⟨n, hn⟩ := hxhit ⟨U, hU⟩ hpos
    exact ⟨T^[n] x, hn, ⟨n, rfl⟩⟩

omit [SecondCountableTopology X] in
/-- Orbit balls of the same radius have the same positive measure, so a sufficiently large
finite union of half-radius balls meets every half-radius ball. -/
private theorem totallyBounded_orbit (hT : Isometry T) (hmp : MeasurePreserving T μ μ)
    {x : X} (hx : x ∈ μ.support) :
    TotallyBounded (Set.range fun n : ℕ => T^[n] x) := by
  classical
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  let B (n : ℕ) := Metric.ball (T^[n] x) (ε / 2)
  let c := μ (Metric.ball x (ε / 2))
  have hc : 0 < c := (Measure.mem_support_iff_forall x).mp hx _
    (Metric.ball_mem_nhds x (half_pos hε))
  have hmass (n : ℕ) : μ (B n) = c := measure_iterate_ball hT hmp n x _
  have hbig : μ (⋃ n, B n) < μ (⋃ n, B n) + c :=
    ENNReal.lt_add_right (measure_ne_top _ _) hc.ne'
  rw [measure_iUnion_eq_iSup_accumulate, ENNReal.iSup_add] at hbig
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hbig
  have hμ : (⨆ k, μ (accumulate B k)) = μ (⋃ n, B n) :=
    (measure_iUnion_eq_iSup_accumulate (f := B)).symm
  rw [hμ] at hk
  let t := (fun n : ℕ => T^[n] x) '' Set.Iic k
  refine ⟨t, Set.Finite.image _ (Set.finite_Iic k), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmeet : ¬ Disjoint (B n) (accumulate B k) := by
    intro hd
    have hu : B n ∪ accumulate B k ⊆ ⋃ j, B j :=
      union_subset (subset_iUnion B n) (iUnion₂_subset fun j _ => subset_iUnion B j)
    have hle := measure_mono (μ := μ) hu
    rw [measure_union hd (MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
      Metric.isOpen_ball.measurableSet), hmass n, add_comm] at hle
    exact hk.not_ge hle
  obtain ⟨z, hzn, hzk⟩ := Set.not_disjoint_iff.mp hmeet
  obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzk
  refine Set.mem_iUnion₂.mpr ⟨T^[j] x, ⟨j, hj, rfl⟩, ?_⟩
  have hz₁ : dist (T^[n] x) z < ε / 2 := Metric.mem_ball'.mp hzn
  have hz₂ : dist z (T^[j] x) < ε / 2 := Metric.mem_ball.mp hzj
  exact Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith))

private theorem all_dense_of_dense_orbit {K : Type} [MetricSpace K] {R : K → K}
    (hR : Isometry R) (hsurj : Surjective R) {y : K}
    (hd : DenseRange (fun n : ℕ => R^[n] y)) :
    ∀ z : K, DenseRange (fun n : ℕ => R^[n] z) := by
  intro z
  refine Metric.denseRange_iff.mpr fun w ε hε => ?_
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hd z (ε / 2) (half_pos hε)
  obtain ⟨w', rfl⟩ := hsurj.iterate m w
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd w' (ε / 2) (half_pos hε)
  refine ⟨n, ?_⟩
  have hcomm : R^[n] (R^[m] y) = R^[m] (R^[n] y) := ((Function.Commute.refl R).iterate_iterate n m) y
  calc
    dist (R^[m] w') (R^[n] z) ≤
        dist (R^[m] w') (R^[m] (R^[n] y)) + dist (R^[m] (R^[n] y)) (R^[n] z) :=
      dist_triangle _ _ _
    _ = dist w' (R^[n] y) + dist (R^[m] y) z := by
      rw [(isometry_iterate hR m).dist_eq, ← hcomm, (isometry_iterate hR n).dist_eq]
    _ < ε := by rw [dist_comm (R^[m] y) z]; linarith

private theorem compact_model (hT : Isometry T) (hErg : Ergodic T μ) :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K)
      (ν : Measure K) (_ : IsProbabilityMeasure ν) (R : K → K),
      MeasurePreserving R ν ν ∧
      Isometry R ∧ Surjective R ∧ (∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) ∧
      ∃ (π : X → K) (S : Set X), MeasurableSet S ∧ μ Sᶜ = 0 ∧
        MeasurePreserving π μ ν ∧ Set.InjOn π S ∧
        (∀ x ∈ S, π (T x) = R (π x)) ∧
        (∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) := by
  classical
  let Y := μ.support
  let K := UniformSpace.Completion Y
  let ι : Y → K := (↑)
  have hι : Isometry ι := UniformSpace.Completion.coe_isometry
  have hdι : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hTY : Set.MapsTo T Y Y := mapsTo_support hT hErg.toMeasurePreserving
  let TY : Y → Y := fun x => ⟨T x, hTY x.property⟩
  have hTYi : Isometry TY := Isometry.of_dist_eq fun a b => hT.dist_eq a b
  let R : K → K := UniformSpace.Completion.map TY
  have hR : Isometry R := hTYi.completion_map
  have hιR : Function.Semiconj ι TY R :=
    fun z => (UniformSpace.Completion.map_coe hTYi.uniformContinuous z).symm
  have hsub : Function.Semiconj (Subtype.val : Y → X) TY T := fun _ => rfl
  have horbits := ae_dense_in_support hT hErg
  obtain ⟨x, ⟨hx, hxd⟩, ⟨_, hTxd⟩⟩ :=
    (horbits.and (hErg.toMeasurePreserving.quasiMeasurePreserving.ae horbits)).exists
  have htb : TotallyBounded (Y : Set X) := by
    change TotallyBounded μ.support
    rw [← hxd]
    exact (totallyBounded_orbit hT hErg.toMeasurePreserving hx).closure
  have htbY : TotallyBounded (Set.univ : Set Y) := by
    have H := totallyBounded_preimage (f := (Subtype.val : Y → X)) isometry_subtype_coe.isUniformInducing htb
    rwa [show ((Subtype.val : Y → X) ⁻¹' Y) = Set.univ from
      Set.eq_univ_of_forall fun z => z.property] at H
  have htbK : TotallyBounded (Set.range ι) := by
    rw [← Set.image_univ]
    exact htbY.image hι.uniformContinuous
  let : CompactSpace K := ⟨by
    rw [← hdι.closure_eq]
    exact htbK.closure.isCompact_of_isClosed isClosed_closure⟩
  have hd (z : Y) (hz : closure (Set.range fun n : ℕ => T^[n] z.val) = Y) :
      DenseRange (fun n : ℕ => R^[n] (ι z)) := by
    have hdY : DenseRange (fun n : ℕ => TY^[n] z) := by
      refine Metric.denseRange_iff.mpr fun y ε hε => ?_
      have hy : y.val ∈ closure (Set.range fun n : ℕ => T^[n] z.val) :=
        hz.symm ▸ y.property
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp hy ε hε
      exact ⟨n, by simpa only [Subtype.dist_eq, hsub.iterate_right n z] using hn⟩
    have hcomp : ι ∘ (fun n : ℕ => TY^[n] z) = fun n : ℕ => R^[n] (ι z) :=
      funext fun n => hιR.iterate_right n z
    rw [← hcomp]
    exact hdι.comp hdY hι.continuous
  let y : Y := ⟨x, hx⟩
  have hd0 := hd y hxd
  have hd1 := hd (TY y) hTxd
  have hRsurj : Surjective R := by
    have H : DenseRange R := Dense.mono (show
        Set.range (fun n : ℕ => R^[n] (ι (TY y))) ⊆ Set.range R from by
      rintro _ ⟨n, rfl⟩
      refine ⟨R^[n] (ι y), ?_⟩
      change R (R^[n] (ι y)) = R^[n] (ι (TY y))
      rw [hιR y, ← Function.iterate_succ_apply, Function.iterate_succ_apply']) hd1
    exact Set.range_eq_univ.mp (((isCompact_range hR.continuous).isClosed.closure_eq).symm.trans
      H.closure_eq)
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hYmeas : MeasurableSet (Y : Set X) := Measure.isClosed_support.measurableSet
  let π : X → K := Function.extend (Subtype.val : Y → X) ι (fun _ => ι y)
  have hπ : Measurable π :=
    (MeasurableEmbedding.subtype_coe hYmeas).measurable_extend
      hι.continuous.measurable measurable_const
  have hπY (z : Y) : π z.val = ι z := Subtype.val_injective.extend_apply _ _ _
  let ν := Measure.map π μ
  have hπmp : MeasurePreserving π μ ν := ⟨hπ, rfl⟩
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have hsemi (z : X) (hz : z ∈ Y) : π (T z) = R (π z) := by
    calc
      π (T z) = ι (TY ⟨z, hz⟩) := hπY (TY ⟨z, hz⟩)
      _ = R (π z) := (hιR ⟨z, hz⟩).trans (congrArg R (hπY ⟨z, hz⟩).symm)
  have hRmp : MeasurePreserving R ν ν := by
    refine ⟨hR.continuous.measurable, ?_⟩
    rw [show ν = μ.map π by rfl, Measure.map_map hR.continuous.measurable hπ]
    have hae : R ∘ π =ᵐ[μ] π ∘ T := by
      filter_upwards [μ.support_mem_ae] with z hz using (hsemi z hz).symm
    rw [Measure.map_congr hae, ← Measure.map_map hπ hErg.measurable, hErg.map_eq]
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ν, inferInstance,
    R, hRmp, hR, hRsurj, all_dense_of_dense_orbit hR hRsurj hd0,
    π, Y, hYmeas, μ.measure_compl_support, hπmp, ?_, hsemi, ?_⟩
  · intro a ha b hb hab
    rw [hπY ⟨a, ha⟩, hπY ⟨b, hb⟩] at hab
    exact congrArg Subtype.val (hι.injective hab)
  · intro E hE
    have hEY := hE.preimage (MeasurableEmbedding.subtype_coe hYmeas).measurable
    have hYb : (inferInstance : MeasurableSpace Y) = (borel K).comap ι :=
      BorelSpace.measurable_eq.trans
        ((congrArg (@borel Y) hι.isEmbedding.isInducing.eq_induced).trans borel_comap)
    have hEY' : MeasurableSet[(borel K).comap ι] (Subtype.val ⁻¹' E : Set Y) :=
      Eq.mp (congrArg (fun m => MeasurableSet[m] (Subtype.val ⁻¹' E : Set Y)) hYb) hEY
    obtain ⟨F, hF, hFE⟩ := hEY'
    refine ⟨F, hF, ?_⟩
    filter_upwards [μ.support_mem_ae] with z hz
    change (z ∈ E) = (π z ∈ F)
    apply propext
    rw [hπY ⟨z, hz⟩]
    exact (Set.ext_iff.mp hFE ⟨z, hz⟩).symm

end CompactModel

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

open scoped ComplexInnerProductSpace

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
private theorem rankOne_compact (a : H) : IsCompactOperator (rankOne ℂ a a) := by
  have h : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  rw [rankOne_def']
  exact (h.comp_clm (innerSL ℂ a)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ a)

omit [CompleteSpace H] in
/-- A finite net of an isometric orbit detects every rank-one operator from that orbit by a
uniformly positive sum of quadratic forms. -/
private theorem rankOne_separated_from_zero {v : ℕ → H}
    (htb : TotallyBounded (Set.range v)) {r : ℝ} (hr : 0 < r)
    (hv : ∀ n, ‖v n‖ = r) :
    ∃ (F : (H →L[ℂ] H) →L[ℝ] ℝ) (c : ℝ), 0 < c ∧
      ∀ n, c ≤ F (rankOne ℂ (v n) (v n)) := by
  classical
  obtain ⟨s, hs, hsnet⟩ := Metric.totallyBounded_iff.mp htb (r / 2) (half_pos hr)
  let eval (z : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ H z)
  let F : (H →L[ℂ] H) →L[ℝ] ℝ :=
    ∑ z ∈ hs.toFinset, Complex.reCLM.comp ((eval z).restrictScalars ℝ)
  refine ⟨F, (r ^ 2 / 2) ^ 2, by positivity, fun n => ?_⟩
  have hform (z : H) :
      (⟪z, rankOne ℂ (v n) (v n) z⟫).re = ‖⟪v n, z⟫‖ ^ 2 := by
    rw [inner_right_rankOne_apply, ← inner_conj_symm z (v n), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum : F (rankOne ℂ (v n) (v n)) = ∑ z ∈ hs.toFinset, ‖⟪v n, z⟫‖ ^ 2 := by
    dsimp only [F]
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl (fun z _ => hform z)
  obtain ⟨z, hzs, hz⟩ := Set.mem_iUnion₂.mp (hsnet (Set.mem_range_self n))
  have hz' : ‖v n - z‖ < r / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hle : r ^ 2 ≤ ‖⟪v n, z⟫‖ + ‖v n‖ * ‖v n - z‖ := by
    calc
      r ^ 2 = ‖⟪v n, v n⟫‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow]
        change r ^ 2 = ‖(‖v n‖ : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hv]
      _ = ‖⟪v n, z⟫ + ⟪v n, v n - z⟫‖ := by rw [← inner_add_right, add_sub_cancel]
      _ ≤ ‖⟪v n, z⟫‖ + ‖⟪v n, v n - z⟫‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (norm_inner_le_norm (𝕜 := ℂ) (v n) (v n - z)) _
  have hhalf : r ^ 2 / 2 ≤ ‖⟪v n, z⟫‖ := by
    rw [hv] at hle
    nlinarith [mul_lt_mul_of_pos_left hz' hr]
  rw [hsum]
  refine (pow_le_pow_left₀ (by positivity) hhalf 2).trans ?_
  exact Finset.single_le_sum (f := fun z => ‖⟪v n, z⟫‖ ^ 2) (fun _ _ => sq_nonneg _)
    (hs.mem_toFinset.mpr hzs)

/-- Cesàro averages of rank-one operators along a precompact orbit have a nonzero compact
self-adjoint limit along a subsequence, and that limit commutes with the isometry. -/
private theorem exists_compact_commuting (U : H →ₗᵢ[ℂ] H) (W : Submodule ℂ H)
    (hW : IsClosed (W : Set H)) (hUW : Set.MapsTo U W W) (w : H)
    (hw : w ∈ W) (hw₀ : w ≠ 0) (htb : TotallyBounded (Set.range fun n : ℕ => U^[n] w)) :
    ∃ B : H →L[ℂ] H, B ≠ 0 ∧ IsCompactOperator B ∧ B.IsSymmetric ∧
      (∀ z, B z ∈ W) ∧ (∀ z, B (U z) = U (B z)) := by
  classical
  let v (n : ℕ) := U^[n] w
  let g (a : H) := rankOne ℂ a a
  let A (n : ℕ) := g (v n)
  have hv (n : ℕ) : ‖v n‖ = ‖w‖ := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [v, Function.iterate_succ_apply', U.norm_map] using ih
  have hg : Continuous g := by
    change Continuous (fun x : H => ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ x) x)
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ : H →L⋆[ℂ] H →L[ℂ] ℂ).continuous)).clm_apply continuous_id
  have htA : TotallyBounded (Set.range A) := by
    refine ((htb.closure.isCompact_of_isClosed isClosed_closure).image hg).totallyBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨v n, subset_closure (Set.mem_range_self n), rfl⟩
  let C := closure (convexHull ℝ (Set.range A))
  have hC : IsCompact C :=
    ((totallyBounded_convexHull.mpr htA).closure).isCompact_of_isClosed isClosed_closure
  let D (n : ℕ) := birkhoffAverage ℝ U g (n + 1) w
  have hDC (n : ℕ) : D n ∈ C := by
    have hn : 0 < ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
      positivity
    apply subset_closure
    simpa [D, birkhoffAverage, birkhoffSum, Finset.centerMass, A, v] using
      (Finset.range (n + 1)).centerMass_mem_convexHull (R := ℝ) (s := Set.range A)
        (w := fun _ => 1) (fun _ _ => zero_le_one) hn (fun i _ => Set.mem_range_self i)
  obtain ⟨B, hB, φ, hφ, hlim⟩ := hC.isSeqCompact hDC
  have hBcompact : IsCompactOperator B := by
    let P := (compactOperator (RingHom.id ℂ) H H).restrictScalars ℝ
    exact closure_minimal
      (convexHull_min (Set.range_subset_iff.mpr fun n => show A n ∈ P from rankOne_compact _)
        P.convex) isClosed_setOfPred_isCompactOperator hB
  have hBsymm : B.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    let : StarModule ℝ (H →L[ℂ] H) :=
      ⟨fun r A => by rw [← smul_one_smul ℂ r A, star_smul, star_smul, star_one, smul_one_smul]⟩
    let P := selfAdjoint.submodule ℝ (H →L[ℂ] H)
    have hP : IsClosed (P : Set (H →L[ℂ] H)) := by
      change IsClosed {A : H →L[ℂ] H | star A = A}
      exact isClosed_eq continuous_star continuous_id
    change B ∈ P
    refine closure_minimal (convexHull_min (Set.range_subset_iff.mpr ?_) P.convex) hP hB
    intro n
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_rankOne_self _)
  have hBW (z : H) : B z ∈ W := by
    let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H z).restrictScalars ℝ
    let P := (W.restrictScalars ℝ).comap ev.toLinearMap
    refine closure_minimal (convexHull_min (Set.range_subset_iff.mpr ?_) P.convex)
      (hW.preimage ev.continuous) hB
    intro n
    change g (v n) z ∈ W
    rw [show g (v n) z = ⟪v n, z⟫ • v n from rfl]
    exact W.smul_mem _ (hUW.iterate n hw)
  obtain ⟨F, c, hc, hF⟩ := rankOne_separated_from_zero htb (norm_pos_iff.mpr hw₀) hv
  have hF' : B ∈ F ⁻¹' Set.Ici c := by
    have hsub : Set.range A ⊆ F ⁻¹' Set.Ici c := by
      rintro _ ⟨n, rfl⟩
      exact hF n
    exact closure_minimal (convexHull_min hsub ((convex_Ici c).linear_preimage F.toLinearMap))
      (isClosed_Ici.preimage F.continuous) hB
  have hBne : B ≠ 0 := by
    intro h
    change c ≤ F B at hF'
    rw [h, map_zero] at hF'
    exact hc.not_ge hF'
  refine ⟨B, hBne, hBcompact, hBsymm, hBW, fun z => ?_⟩
  let D' (n : ℕ) := birkhoffAverage ℝ U g (n + 1) (U w)
  have hshift : Tendsto (fun n => D' (φ n) - D (φ n)) atTop (𝓝 0) := by
    have H := tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ
      (f := (U : H → H)) (g := g) (x := w) htA.isBounded
    exact H.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hlim' : Tendsto (fun n => D' (φ n)) atTop (𝓝 B) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hshift.add hlim
  have hcomm (n : ℕ) : D' n (U z) = U (D n z) := by
    have hsmul (r : ℝ) (x : H) : U (r • x) = r • U x :=
      map_smul (U.toContinuousLinearMap.restrictScalars ℝ) r x
    have hsum (a : ℕ → H) : U (∑ i ∈ Finset.range (n + 1), a i) =
        ∑ i ∈ Finset.range (n + 1), U (a i) :=
      map_sum U.toLinearMap a _
    simp only [D', D, birkhoffAverage, birkhoffSum, _root_.smul_apply, _root_.sum_apply,
      hsmul, hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (U : H → H)^[i] (U w) = U ((U : H → H)^[i] w) :=
      (Function.iterate_succ_apply (U : H → H) i w).symm.trans
        (Function.iterate_succ_apply' (U : H → H) i w)
    rw [hi]
    simp only [g, rankOne_apply, U.inner_map_map]
    exact (map_smul U.toLinearMap _ _).symm
  have hleft := ((ContinuousLinearMap.apply ℂ H (U z)).continuous.tendsto B).comp hlim'
  have hright := (U.continuous.tendsto (B z)).comp
    (((ContinuousLinearMap.apply ℂ H z).continuous.tendsto B).comp hlim)
  exact tendsto_nhds_unique (f := fun n => D' (φ n) (U z)) hleft
    (hright.congr fun n => (hcomm (φ n)).symm)

private theorem eigenvector_in_invariant_submodule (U : H →ₗᵢ[ℂ] H) (W : Submodule ℂ H)
    (hW : IsClosed (W : Set H)) (hUW : Set.MapsTo U W W) {w : H}
    (hw : w ∈ W) (hw₀ : w ≠ 0) (htb : TotallyBounded (Set.range fun n : ℕ => U^[n] w)) :
    ∃ z ∈ W, z ≠ 0 ∧ ∃ c : ℂ, U z = c • z := by
  obtain ⟨B, hB₀, hBc, hBs, hBW, hBU⟩ := exists_compact_commuting U W hW hUW w hw hw₀ htb
  obtain ⟨b, hb, hb₀⟩ : ∃ b : ℂ, HasEigenvalue (B : Module.End ℂ H) b ∧ b ≠ 0 := by
    contrapose! hB₀
    exact (B.eq_zero_of_forall_hasEigenvalue_eq_zero hBc hBs).mp hB₀
  let V := eigenspace (B : Module.End ℂ H) b
  let : FiniteDimensional ℂ V := ContinuousLinearMap.finite_dimensional_eigenspace (T := B) hBc b hb₀
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hb)
  have hinv (z : H) (hz : z ∈ V) : U z ∈ V := by
    have hz' : B z = b • z := mem_eigenspace_iff.mp hz
    apply mem_eigenspace_iff.mpr
    change B (U z) = b • U z
    rw [hBU, hz', map_smul]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (U.toLinearMap.restrict hinv : Module.End ℂ V)
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  obtain ⟨hz, hz₀⟩ := hasEigenvector_iff.mp hz
  have hzB : B z.val = b • z.val := mem_eigenspace_iff.mp z.property
  have hzW : z.val ∈ W := by
    have H := W.smul_mem b⁻¹ (hBW z.val)
    rwa [hzB, smul_smul, inv_mul_cancel₀ hb₀, one_smul] at H
  refine ⟨z.val, hzW, fun h => hz₀ (Subtype.ext h), c, ?_⟩
  exact congrArg Subtype.val (mem_eigenspace_iff.mp hz)

private theorem spans_eigenvectors (U : H →ₗᵢ[ℂ] H)
    (htb : ∀ w : H, TotallyBounded (Set.range fun n : ℕ => U^[n] w)) :
    (Submodule.span ℂ { z : H | ∃ c : ℂ, U z = c • z }).topologicalClosure = ⊤ := by
  let E := { z : H | ∃ c : ℂ, U z = c • z }
  let S := Submodule.span ℂ E
  let W := Sᗮ
  suffices h : W = ⊥ by
    change S.topologicalClosure = ⊤
    rw [← S.orthogonal_orthogonal_eq_closure, show Sᗮ = ⊥ from h, Submodule.bot_orthogonal_eq_top]
  have hchar (w : H) : w ∈ W ↔ ∀ z ∈ E, ⟪w, z⟫ = 0 := by
    rw [Submodule.mem_orthogonal']
    change (Submodule.span ℂ E ≤ (innerSL ℂ w).ker) ↔ _
    exact Submodule.span_le
  have hUW : Set.MapsTo U W W := by
    intro w hw
    refine (hchar _).mpr fun z ⟨c, hc⟩ => ?_
    by_cases hz : z = 0
    · simp [hz]
    have hc₀ : c ≠ 0 := fun h =>
      hz (U.injective (by simpa [h] using hc))
    have hz' : U (c⁻¹ • z) = z := by
      rw [map_smul, hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
    rw [← hz', U.inner_map_map, inner_smul_right, (hchar w).mp hw z ⟨c, hc⟩, mul_zero]
  by_contra hW
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff W).mp hW
  obtain ⟨z, hzW, hz₀, hzE⟩ :=
    eigenvector_in_invariant_submodule U W S.isClosed_orthogonal hUW hw hw₀ (htb w)
  exact hz₀ (inner_self_eq_zero.mp ((hchar z).mp hzW z hzE))

end Spectrum

section Koopman

variable {K : Type} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [IsProbabilityMeasure ν] {R : K → K}

/-- The translates of a bounded continuous function by iterates of an isometry are
equicontinuous, and hence precompact in the uniform norm as well as in L². -/
private theorem koopman_continuous_orbit (hR : Isometry R) (hmp : MeasurePreserving R ν ν)
    (g : BoundedContinuousFunction K ℂ) :
    TotallyBounded (Set.range fun n : ℕ =>
      (Lp.compMeasurePreserving R hmp)^[n] (BoundedContinuousFunction.toLp 2 ν ℂ g)) := by
  let G (n : ℕ) := BoundedContinuousFunction.mkOfCompact
    (g.toContinuousMap.comp ⟨R^[n], (isometry_iterate hR n).continuous⟩)
  have heq : UniformEquicontinuous
      ((↑) : Set.range G → K → ℂ) := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδg⟩ :=
      Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
    refine ⟨δ, hδ, fun x y hxy f => ?_⟩
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    change dist (g (R^[n] x)) (g (R^[n] y)) < ε
    exact hδg (by rwa [(isometry_iterate hR n).dist_eq])
  have hc : IsCompact (closure (Set.range G)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.range g) (isCompact_range g.continuous) _
      (by rintro _ x ⟨n, rfl⟩; exact ⟨R^[n] x, rfl⟩) heq.equicontinuous
  let J : (BoundedContinuousFunction K ℂ) →L[ℂ] Lp ℂ 2 ν := BoundedContinuousFunction.toLp 2 ν ℂ
  have hJ (n : ℕ) : (Lp.compMeasurePreserving R hmp)^[n] (J g) = J (G n) := by
    rw [Lp.compMeasurePreserving_iterate]
    apply Lp.ext
    have hg : (J g : K → ℂ) =ᵐ[ν] g := BoundedContinuousFunction.coeFn_toLp 2 ν ℂ g
    filter_upwards [Lp.coeFn_compMeasurePreserving (J g) (hmp.iterate n),
      (hmp.iterate n).quasiMeasurePreserving.ae hg,
      BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (G n)] with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  refine (hc.image J.continuous).totallyBounded.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨G n, subset_closure (Set.mem_range_self n), (hJ n).symm⟩

private theorem koopman_orbit (hR : Isometry R) (hmp : MeasurePreserving R ν ν)
    (f : Lp ℂ 2 ν) :
    TotallyBounded (Set.range fun n : ℕ => (Lp.compMeasurePreserving R hmp)^[n] f) := by
  let J : (BoundedContinuousFunction K ℂ) →L[ℂ] Lp ℂ 2 ν := BoundedContinuousFunction.toLp 2 ν ℂ
  have hd : DenseRange J := BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ ENNReal.ofNat_ne_top
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hd f (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hcov⟩ :=
    Metric.totallyBounded_iff.mp (koopman_continuous_orbit hR hmp g) (ε / 2) (half_pos hε)
  let U : Lp ℂ 2 ν → Lp ℂ 2 ν := Lp.compMeasurePreserving R hmp
  have hU : Isometry U := Lp.isometry_compMeasurePreserving hmp
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨x, hxs, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self n))
  refine Set.mem_iUnion₂.mpr ⟨x, hxs, Metric.mem_ball.mpr ?_⟩
  have h₁ : dist (U^[n] f) (U^[n] (J g)) < ε / 2 := by
    rwa [(isometry_iterate hU n).dist_eq]
  have h₂ : dist (U^[n] (J g)) x < ε / 2 := hx
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end Koopman

section Pullback

variable {X K : Type} [MeasurableSpace X] [MeasurableSpace K]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure K} [IsProbabilityMeasure ν]
    {π : X → K}

/-- The pullback is onto L² when every measurable set is a pullback modulo null sets. -/
private theorem lp_pullback_surjective (hπ : MeasurePreserving π μ ν)
    (hsets : ∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) :
    Function.Surjective (Lp.compMeasurePreserving π hπ : Lp ℂ 2 ν → Lp ℂ 2 μ) := by
  let J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hπ
  intro f
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun f => f ∈ Set.range J) ?_ ?_
    J.isometry.isClosedEmbedding.isClosed_range f
  · intro c E hE hμE
    obtain ⟨F, hF, hEF⟩ := hsets E hE
    refine ⟨indicatorConstLp 2 hF (measure_ne_top ν F) c, ?_⟩
    change Lp.compMeasurePreserving π hπ _ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving, Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    have hpre := indicatorConstLp_coeFn (p := 2) (μ := μ) (c := c)
      (hs := hF.preimage hπ.measurable) (hμs := measure_ne_top μ _)
    have hset := indicatorConstLp_coeFn (p := 2) (μ := μ) (c := c) (hs := hE)
      (hμs := hμE.ne)
    filter_upwards [hpre, hset, hEF] with x hx hy hxy
    rw [hx, hy]
    by_cases h : x ∈ E
    · have h' : x ∈ π ⁻¹' F := (Iff.of_eq hxy).mp h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    · have h' : x ∉ π ⁻¹' F := fun hf => h ((Iff.of_eq hxy).mpr hf)
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  · rintro _ _ _ _ _ ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g + h, (map_add J g h).trans (congrArg₂ (· + ·) hg hh)⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem lp_pullback_semiconj (hπ : MeasurePreserving π μ ν)
    {T : X → X} {R : K → K} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R ν ν)
    (hsemi : ∀ᵐ x ∂μ, π (T x) = R (π x)) :
    Function.Semiconj (Lp.compMeasurePreserving π hπ : Lp ℂ 2 ν → Lp ℂ 2 μ)
      (Lp.compMeasurePreserving R hR) (Lp.compMeasurePreserving T hT) := by
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving R hR f) hπ,
    Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving π hπ f) hT,
    hπ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hR),
    hT.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hπ), hsemi]
    with x h₁ h₂ h₃ h₄ hx
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hx]

end Pullback

end OMA.P_mo_121036

open OMA.P_mo_121036

/-- The completion of the support gives a compact minimal isometry, and precompactness
of the Koopman orbits gives density of the span of its eigenfunctions. -/
theorem OMA.solution : type_of% @OMA.S_mo_121036.main := by
  intro X _ _ _ _ μ _ T hT hErg
  obtain ⟨K, mK, cK, sK, bK, ν, pν, R, hRmp, hR, hRsurj, hRmin,
    π, S, hS, hSnull, hπ, hπinj, hπsemi, hsets⟩ := compact_model hT hErg
  let : MetricSpace K := mK
  let : CompactSpace K := cK
  let : MeasurableSpace K := sK
  let : BorelSpace K := bK
  let : IsProbabilityMeasure ν := pν
  refine ⟨?_, K, mK, cK, sK, bK, ν, pν, R, hR, hRsurj, hRmin,
    π, S, hS, hSnull, hπ, hπinj, hπsemi, hsets⟩
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ T hErg.toMeasurePreserving
  let V : Lp ℂ 2 ν → Lp ℂ 2 ν := Lp.compMeasurePreserving R hRmp
  let J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hπ
  have hsemi : Function.Semiconj J V U := by
    refine lp_pullback_semiconj hπ hErg.toMeasurePreserving hRmp ?_
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ S from hSnull] with x hx using hπsemi x hx
  change (Submodule.span ℂ {f : Lp ℂ 2 μ | ∃ c : ℂ, U f = c • f}).topologicalClosure = ⊤
  refine spans_eigenvectors U fun f => ?_
  obtain ⟨g, hg⟩ := lp_pullback_surjective hπ hsets f
  change J g = f at hg
  rw [← hg]
  have hseq : (fun n : ℕ => U^[n] (J g)) = J ∘ (fun n : ℕ => V^[n] g) :=
    funext fun n => (hsemi.iterate_right n g).symm
  rw [hseq, Set.range_comp]
  exact (koopman_orbit hR hRmp g).image J.isometry.uniformContinuous
