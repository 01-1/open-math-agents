import OMAStatements.S_mo_383289

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Pointwise

namespace OMA.S_mo_383289

/-! ### Basic measure properties of `uniformBallMeasure` and `uniformIntervalMeasure` -/

private lemma unitBall_vol_pos (d : ℕ) : 0 < volume (unitBall d) :=
  Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one

private lemma unitBall_vol_ne_zero (d : ℕ) : volume (unitBall d) ≠ 0 :=
  (unitBall_vol_pos d).ne'

private lemma unitBall_vol_ne_top (d : ℕ) : volume (unitBall d) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

private lemma isProbabilityMeasure_uniformBallMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformBallMeasure d) := by
  constructor
  simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (unitBall_vol_ne_zero d) (unitBall_vol_ne_top d)

private lemma volume_Icc_neg_one_one : volume (Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_uniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure := by
  constructor
  simp only [uniformIntervalMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_Icc_neg_one_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma volume_hyperplane_eq_zero (d : ℕ) (hd : 0 < d) (b : ℝ) :
    volume (hyperplane d hd b) = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (⟨0, hd⟩ : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker L
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) ∈ K := htop.symm ▸ Submodule.mem_top
    have h0 : L (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) = 0 := hmem
    simp [L] at h0
  have hK_zero : volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  let v : EuclideanSpace ℝ (Fin d) := b • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hpre : (fun x ↦ x + v) ⁻¹' hyperplane d hd b = (K : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [mem_preimage, hyperplane, mem_ofPred_eq, SetLike.mem_coe, K, LinearMap.mem_ker, L,
      ContinuousLinearMap.coe_coe, PiLp.add_apply, v, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, mul_one, add_eq_right]
    rfl
  rw [← measure_preimage_add_right volume v (hyperplane d hd b), hpre, hK_zero]

private lemma measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) :=
  measurableSet_closedBall

private lemma measurable_coord0 (d : ℕ) (hd : 0 < d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, hd⟩) :=
  (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.measurable

private lemma uniformBallMeasure_hyperplane_eq_zero (d : ℕ) (hd : 0 < d) (b : ℝ) :
    uniformBallMeasure d (hyperplane d hd b) = 0 := by
  simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_unitBall d)]
  have hle : volume (hyperplane d hd b ∩ unitBall d) ≤ volume (hyperplane d hd b) :=
    measure_mono inter_subset_left
  rw [volume_hyperplane_eq_zero d hd b, nonpos_iff_eq_zero] at hle
  rw [hle, mul_zero]

private lemma volume_neg_set {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume ((-1 : ℝ) • s) = volume s := by
  rw [Measure.addHaar_smul volume (-1 : ℝ) s]
  simp

private lemma uniformBallMeasure_gt_eq_lt_neg (d : ℕ) (hd : 0 < d) (b : ℝ) :
    uniformBallMeasure d {x | b < x.ofLp ⟨0, hd⟩} =
      uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < -b} := by
  simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_unitBall d)]
  congr 1
  have hsmul : (-1 : ℝ) • ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < -b} ∩ unitBall d) =
      {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} ∩ unitBall d := by
    ext x
    simp only [mem_smul_set, mem_inter_iff, mem_ofPred_eq, unitBall, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith
      · simpa [norm_smul] using hy2
    · rintro ⟨hx1, hx2⟩
      refine ⟨(-1 : ℝ) • x, ⟨?_, ?_⟩, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith
      · simpa [norm_smul] using hx2
      · simp
  rw [← hsmul, volume_neg_set]

private lemma uniformBallMeasure_lt_add_gt (d : ℕ) (hd : 0 < d) (b : ℝ) :
    uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b} +
      uniformBallMeasure d {x | b < x.ofLp ⟨0, hd⟩} = 1 := by
  have := isProbabilityMeasure_uniformBallMeasure d
  have hlt_m : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} :=
    measurableSet_lt (measurable_coord0 d hd) measurable_const
  have hgt_m : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} :=
    measurableSet_lt measurable_const (measurable_coord0 d hd)
  have heq_m : MeasurableSet (hyperplane d hd b) :=
    measurableSet_eq_fun (measurable_coord0 d hd) measurable_const
  have hd1 : Disjoint {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} (hyperplane d hd b) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt hx1 hx2
  have hd2 : Disjoint ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∪ hyperplane d hd b)
      {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦
        lt_asymm (mem_ofPred_eq.mp hx1) (mem_ofPred_eq.mp hx2),
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt (mem_ofPred_eq.mp hx2) hx1.symm⟩
  have hunion : {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∪ hyperplane d hd b ∪
      {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} = univ := by
    ext x
    simp only [mem_union, mem_ofPred_eq, hyperplane, mem_univ, iff_true]
    rcases lt_trichotomy (x.ofLp ⟨0, hd⟩) b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htot : uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b} +
      uniformBallMeasure d (hyperplane d hd b) +
      uniformBallMeasure d {x | b < x.ofLp ⟨0, hd⟩} = 1 := by
    rw [← measure_union hd1 heq_m, ← measure_union hd2 hgt_m, hunion, measure_univ]
  rwa [uniformBallMeasure_hyperplane_eq_zero d hd b, add_zero] at htot

private lemma uniformBallMeasure_ge_eq_gt (d : ℕ) (hd : 0 < d) (b : ℝ) :
    uniformBallMeasure d {x | b ≤ x.ofLp ⟨0, hd⟩} =
      uniformBallMeasure d {x | b < x.ofLp ⟨0, hd⟩} := by
  have hgt_m : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} :=
    measurableSet_lt measurable_const (measurable_coord0 d hd)
  have hunion : {x : EuclideanSpace ℝ (Fin d) | b ≤ x.ofLp ⟨0, hd⟩} =
      hyperplane d hd b ∪ {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} := by
    ext x; simp [hyperplane, le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint (hyperplane d hd b) {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩} :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt hx2 hx1.symm
  rw [hunion, measure_union hdisj hgt_m, uniformBallMeasure_hyperplane_eq_zero, zero_add]

/-! ### Convex hull / hyperplane disjointness characterization -/

private lemma disjoint_hyperplane_convexHull_iff (d : ℕ) (hd : 0 < d) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Disjoint (hyperplane d hd b) (convexHull ℝ (Set.range X)) ↔
      (∀ i : Fin n, (X i).ofLp ⟨0, hd⟩ < b) ∨ (∀ i : Fin n, b < (X i).ofLp ⟨0, hd⟩) := by
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot
    have hXi : X i ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨i, rfl⟩
    have hXj : X j ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨j, rfl⟩
    by_cases heq : (X j).ofLp ⟨0, hd⟩ = (X i).ofLp ⟨0, hd⟩
    · have hjb : (X j).ofLp ⟨0, hd⟩ = b := le_antisymm hj (heq ▸ hi)
      exact Set.disjoint_left.mp hdisj hjb hXj
    · have hlt : (X j).ofLp ⟨0, hd⟩ < (X i).ofLp ⟨0, hd⟩ := lt_of_le_of_ne (hj.trans hi) heq
      set a : ℝ := (X j).ofLp ⟨0, hd⟩
      set c : ℝ := (X i).ofLp ⟨0, hd⟩
      have hca : 0 < c - a := sub_pos.mpr hlt
      let t : ℝ := (b - a) / (c - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj) hca.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (c - b) / (c - a) := by
          dsimp only [t]; field_simp [hca.ne']; ring
        rw [this]
        exact div_nonneg (sub_nonneg.mpr hi) hca.le
      have hz_conv : (1 - t) • X j + t • X i ∈ convexHull ℝ (Set.range X) :=
        convex_convexHull ℝ (Set.range X) hXj hXi ht1 ht0 (sub_add_cancel 1 t)
      have hz_hyp : ((1 - t) • X j + t • X i).ofLp ⟨0, hd⟩ = b := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - t) * a + t * c = b
        dsimp only [t]
        field_simp [hca.ne']
        ring
      exact Set.disjoint_left.mp hdisj hz_hyp hz_conv
  · rintro (hlt | hgt)
    · have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | z.ofLp ⟨0, hd⟩ < b} := by
        intro x hx y hy u v hu hv huv
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le hu with rfl | hu'
        · have hv1 : v = 1 := by linarith
          simpa [hv1] using hy
        · have h1 := mul_lt_mul_of_pos_left hx hu'
          have h2 := mul_le_mul_of_nonneg_left hy.le hv
          have h3 : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
          linarith
      have hsub : convexHull ℝ (Set.range X) ⊆ {z : EuclideanSpace ℝ (Fin d) | z.ofLp ⟨0, hd⟩ < b} :=
        convexHull_min (by rintro _ ⟨i, rfl⟩; exact hlt i) hconv
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ ne_of_lt (hsub hz2) hz1
    · have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | b < z.ofLp ⟨0, hd⟩} := by
        intro x hx y hy u v hu hv huv
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le hu with rfl | hu'
        · have hv1 : v = 1 := by linarith
          simpa [hv1] using hy
        · have h1 := mul_lt_mul_of_pos_left hx hu'
          have h2 := mul_le_mul_of_nonneg_left hy.le hv
          have h3 : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
          linarith
      have hsub : convexHull ℝ (Set.range X) ⊆ {z : EuclideanSpace ℝ (Fin d) | b < z.ofLp ⟨0, hd⟩} :=
        convexHull_min (by rintro _ ⟨i, rfl⟩; exact hgt i) hconv
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ ne_of_lt (hsub hz2) hz1.symm

/-! ### Part 1: Exact integral representation -/

private lemma expectedRejectionProb_eq_integral (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    expectedRejectionProb d hd n =
      ∫ b in Icc (-1 : ℝ) 1,
        ((uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}).toReal) ^ n := by
  have := isProbabilityMeasure_uniformBallMeasure d
  have := isProbabilityMeasure_uniformIntervalMeasure
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin n ↦ uniformBallMeasure d
  let E_lt : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × ℝ) :=
    {p | ∀ i : Fin n, (p.1 i).ofLp ⟨0, hd⟩ < p.2}
  let E_gt : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × ℝ) :=
    {p | ∀ i : Fin n, p.2 < (p.1 i).ofLp ⟨0, hd⟩}
  let E : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × ℝ) := E_lt ∪ E_gt
  have hE_eq : E = {p | Disjoint (hyperplane d hd p.2) (convexHull ℝ (Set.range p.1))} := by
    ext ⟨X, b⟩
    exact (disjoint_hyperplane_convexHull_iff d hd X b).symm
  have hE_lt_m : MeasurableSet E_lt := by
    have : E_lt = ⋂ i : Fin n, {p : (Fin n → EuclideanSpace ℝ (Fin d)) × ℝ |
        (p.1 i).ofLp ⟨0, hd⟩ < p.2} := by ext p; simp [E_lt]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_snd
    exact (measurable_coord0 d hd).comp ((measurable_pi_apply i).comp measurable_fst)
  have hE_gt_m : MeasurableSet E_gt := by
    have : E_gt = ⋂ i : Fin n, {p : (Fin n → EuclideanSpace ℝ (Fin d)) × ℝ |
        p.2 < (p.1 i).ofLp ⟨0, hd⟩} := by ext p; simp [E_gt]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_snd ?_
    exact (measurable_coord0 d hd).comp ((measurable_pi_apply i).comp measurable_fst)
  have hE_m : MeasurableSet E := hE_lt_m.union hE_gt_m
  -- Tonelli computation in ℝ≥0∞
  let F : ℝ → ℝ≥0∞ := fun b ↦ uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}
  have hF_mono : Monotone F := fun a b hab ↦ measure_mono fun x hx ↦ lt_of_lt_of_le hx hab
  have hF_meas : Measurable F := hF_mono.measurable
  have hlintegral_eq :
      ∫⁻ X, ENNReal.ofReal (rejectionProb d hd X) ∂μn =
        ∫⁻ b in Icc (-1 : ℝ) 1, (F b) ^ n := by
    have hrew : ∀ X, ENNReal.ofReal (rejectionProb d hd X) =
        ∫⁻ b, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b) ∂uniformIntervalMeasure := by
      intro X
      have hsec : MeasurableSet {b : ℝ | (X, b) ∈ E} :=
        hE_m.preimage (measurable_const.prodMk measurable_id)
      have hset_eq : {b : ℝ | Disjoint (hyperplane d hd b) (convexHull ℝ (Set.range X))} =
          {b : ℝ | (X, b) ∈ E} := by
        ext b; simp [hE_eq]
      rw [rejectionProb, hset_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hind : (fun b ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b)) =
          Set.indicator {b : ℝ | (X, b) ∈ E} (1 : ℝ → ℝ≥0∞) := by
        ext b
        by_cases hb : (X, b) ∈ E <;> simp [hb]
      rw [hind, lintegral_indicator_one hsec]
    rw [lintegral_congr hrew,
      lintegral_lintegral_swap (f := fun X b ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b))
        (measurable_const.indicator hE_m).aemeasurable]
    have hinner_X : ∀ b : ℝ,
        (∫⁻ X, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b) ∂μn) =
          (F b) ^ n + (F (-b)) ^ n := by
      intro b
      have hsec : MeasurableSet {X | (X, b) ∈ E} :=
        hE_m.preimage (measurable_id.prodMk measurable_const)
      have hind : (fun X ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b)) =
          Set.indicator {X | (X, b) ∈ E} (1 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
        ext X
        by_cases hX : (X, b) ∈ E <;> simp [hX]
      rw [hind, lintegral_indicator_one hsec]
      let S_lt : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
        Set.univ.pi fun _ : Fin n ↦ {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b}
      let S_gt : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
        Set.univ.pi fun _ : Fin n ↦ {x : EuclideanSpace ℝ (Fin d) | b < x.ofLp ⟨0, hd⟩}
      have hsplit : {X | (X, b) ∈ E} = S_lt ∪ S_gt := by
        ext X; simp [E, E_lt, E_gt, S_lt, S_gt]
      have hdisj : Disjoint S_lt S_gt := by
        refine Set.disjoint_left.mpr fun X h1 h2 ↦ ?_
        have i0 : Fin n := ⟨0, hn⟩
        have hlt0 : (X i0).ofLp ⟨0, hd⟩ < b := h1 i0 (mem_univ i0)
        have hgt0 : b < (X i0).ofLp ⟨0, hd⟩ := h2 i0 (mem_univ i0)
        exact lt_asymm hlt0 hgt0
      have hS_gt_m : MeasurableSet S_gt :=
        MeasurableSet.univ_pi fun _ ↦
          measurableSet_lt measurable_const (measurable_coord0 d hd)
      rw [hsplit, measure_union hdisj hS_gt_m]
      have h1 : μn S_lt = (F b) ^ n := by
        simp [μn, S_lt, Measure.pi_pi, F]
      have h2 : μn S_gt = (F (-b)) ^ n := by
        simp [μn, S_gt, Measure.pi_pi, F, uniformBallMeasure_gt_eq_lt_neg d hd b]
      rw [h1, h2]
    rw [lintegral_congr hinner_X]
    simp only [uniformIntervalMeasure, volume_Icc_neg_one_one, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_add_left (hF_meas.pow_const n)]
    have hsym : ∫⁻ b in Icc (-1 : ℝ) 1, (F (-b)) ^ n = ∫⁻ b in Icc (-1 : ℝ) 1, (F b) ^ n := by
      have himg : (fun b : ℝ ↦ -b) '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
        ext x
        simp only [mem_image, mem_Icc]
        exact ⟨by rintro ⟨b, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
          by rintro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
      conv_rhs => rw [← himg]
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        (fun b _ ↦ (hasDerivAt_neg b).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ neg_inj.mp h)]
      refine setLIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
      simp
    rw [hsym, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  -- Convert ENNReal lintegral equality back to Bochner integral equality
  have hrej_meas : Measurable (rejectionProb d hd (n := n)) := by
    have h1 : Measurable (fun X ↦ ∫⁻ b, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b)
        ∂uniformIntervalMeasure) :=
      (measurable_const.indicator hE_m).lintegral_prod_right'
    have heq : rejectionProb d hd (n := n) = fun X ↦
        (∫⁻ b, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b) ∂uniformIntervalMeasure).toReal := by
      ext X
      have hsec : MeasurableSet {b : ℝ | (X, b) ∈ E} :=
        hE_m.preimage (measurable_const.prodMk measurable_id)
      have hset_eq : {b : ℝ | Disjoint (hyperplane d hd b) (convexHull ℝ (Set.range X))} =
          {b : ℝ | (X, b) ∈ E} := by ext b; simp [hE_eq]
      have hind : (fun b ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X, b)) =
          Set.indicator {b : ℝ | (X, b) ∈ E} (1 : ℝ → ℝ≥0∞) := by
        ext b; by_cases hb : (X, b) ∈ E <;> simp [hb]
      rw [rejectionProb, hset_eq, hind, lintegral_indicator_one hsec]
    rw [heq]
    exact h1.ennreal_toReal
  have hrej_nonneg : ∀ X : Fin n → EuclideanSpace ℝ (Fin d), 0 ≤ rejectionProb d hd X :=
    fun _ ↦ ENNReal.toReal_nonneg
  have hF_real_meas : Measurable (fun b : ℝ ↦ (F b).toReal ^ n) :=
    (hF_meas.ennreal_toReal).pow_const n
  have hF_le_one : ∀ b : ℝ, F b ≤ 1 := fun b ↦ prob_le_one
  have hF_ofReal : ∀ b : ℝ, ENNReal.ofReal ((F b).toReal ^ n) = (F b) ^ n := by
    intro b
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF_le_one b))]
  rw [expectedRejectionProb,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hrej_nonneg) hrej_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ pow_nonneg ENNReal.toReal_nonneg n)
      hF_real_meas.aestronglyMeasurable]
  congr 1
  rw [hlintegral_eq]
  exact (setLIntegral_congr_fun measurableSet_Icc fun b _ ↦ hF_ofReal b).symm

/-! ### Geometric volume bounds on half-balls, spherical caps, and coordinate slabs -/

private lemma volume_halfBall (d : ℕ) (hd : 0 < d) :
    volume ({x : EuclideanSpace ℝ (Fin d) | 0 ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d) =
      (2 : ℝ≥0∞)⁻¹ * volume (unitBall d) := by
  let Bpos : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | 0 ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d
  let Bneg : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x.ofLp ⟨0, hd⟩ < 0} ∩ unitBall d
  have hpos_m : MeasurableSet Bpos :=
    (measurableSet_le measurable_const (measurable_coord0 d hd)).inter
      (measurableSet_unitBall d)
  have hneg_m : MeasurableSet Bneg :=
    (measurableSet_lt (measurable_coord0 d hd) measurable_const).inter
      (measurableSet_unitBall d)
  have hdisj : Disjoint Bpos Bneg :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge (mem_ofPred_eq.mp hx1.1) (mem_ofPred_eq.mp hx2.1)
  have hunion : Bpos ∪ Bneg = unitBall d := by
    ext x
    simp only [mem_union, Bpos, Bneg, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases le_or_gt 0 (x.ofLp ⟨0, hd⟩) with h0 | h0
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h0, h⟩
  have hsym : volume Bneg = volume Bpos := by
    have hgt : volume ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) =
        volume Bpos := by
      have hu : Bpos = (hyperplane d hd 0 ∩ unitBall d) ∪
          ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) := by
        ext x; simp [Bpos, hyperplane, le_iff_eq_or_lt, eq_comm, or_and_right]
      have hd0 : Disjoint (hyperplane d hd 0 ∩ unitBall d)
          ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt hx2.1 hx1.1.symm
      have hm0 : MeasurableSet ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) :=
        (measurableSet_lt measurable_const (measurable_coord0 d hd)).inter
          (measurableSet_unitBall d)
      rw [hu, measure_union hd0 hm0]
      have h0 : volume (hyperplane d hd 0 ∩ unitBall d) = 0 :=
        measure_mono_null inter_subset_left (volume_hyperplane_eq_zero d hd 0)
      rw [h0, zero_add]
    rw [← hgt]
    have hsmul : (-1 : ℝ) • Bneg =
        {x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d := by
      ext x
      simp only [mem_smul_set, Bneg, mem_inter_iff, mem_ofPred_eq, unitBall, Metric.mem_closedBall,
        dist_zero_right]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        exact ⟨by simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith,
          by simpa [norm_smul] using hy2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨(-1 : ℝ) • x,
          ⟨by simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith,
            by simpa [norm_smul] using hx2⟩,
          by simp⟩
    rw [← hsmul, volume_neg_set]
  have h2 : (2 : ℝ≥0∞) * volume Bpos = volume (unitBall d) := by
    calc (2 : ℝ≥0∞) * volume Bpos
        = volume Bpos + volume Bpos := two_mul _
      _ = volume Bpos + volume Bneg := by rw [hsym]
      _ = volume (Bpos ∪ Bneg) := (measure_union hdisj hneg_m).symm
      _ = volume (unitBall d) := by rw [hunion]
  calc volume Bpos
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * volume Bpos) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * volume (unitBall d) := by rw [h2]

private lemma cap_measure_le (d : ℕ) (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    uniformBallMeasure d {x | t ≤ x.ofLp ⟨0, hd⟩} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) := by
  by_cases ht_eq : t = 1
  · subst ht_eq
    have hsub : {x : EuclideanSpace ℝ (Fin d) | 1 ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d ⊆
        hyperplane d hd 1 := by
      intro x ⟨hx1, hxb⟩
      have hnorm : ‖x‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall] using hxb
      have hle : x.ofLp ⟨0, hd⟩ ≤ 1 :=
        (le_abs_self _).trans ((PiLp.norm_apply_le x ⟨0, hd⟩).trans hnorm)
      exact le_antisymm hle hx1
    have hzero : uniformBallMeasure d {x | 1 ≤ x.ofLp ⟨0, hd⟩} = 0 := by
      simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply' (measurableSet_unitBall d)]
      rw [measure_mono_null hsub (volume_hyperplane_eq_zero d hd 1), mul_zero]
    rw [hzero]
    exact bot_le
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin d) := t • e0
    let Bpos : Set (EuclideanSpace ℝ (Fin d)) :=
      {u : EuclideanSpace ℝ (Fin d) | 0 ≤ u.ofLp ⟨0, hd⟩} ∩ unitBall d
    have hsub : {x : EuclideanSpace ℝ (Fin d) | t ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d ⊆
        (fun y ↦ v + y) '' (s • Bpos) := by
      intro x ⟨hxt, hxb⟩
      have hxt' : t ≤ x.ofLp ⟨0, hd⟩ := hxt
      have hnorm : ‖x‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall] using hxb
      let u : EuclideanSpace ℝ (Fin d) := s⁻¹ • (x - v)
      refine ⟨s • u, ⟨u, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · change 0 ≤ u.ofLp ⟨0, hd⟩
        simp only [u, v, e0, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte, mul_one]
        exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (sub_nonneg.mpr hxt')
      · simp only [unitBall, Metric.mem_closedBall, dist_zero_right]
        have hinner : ⟪x, e0⟫_ℝ = x.ofLp ⟨0, hd⟩ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [e0, dotProduct]
        have he0_norm : ‖e0‖ = 1 := by simp [e0]
        have hsq : ‖x - v‖ ^ 2 ≤ 1 - t ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0, he0_norm, mul_one,
            inner_smul_right, hinner]
          have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          nlinarith [hxt', ht0]
        have husq : ‖u‖ ^ 2 ≤ 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_sq]
          rw [inv_mul_le_iff₀ h1t, mul_one]
          exact hsq
        nlinarith [norm_nonneg u]
      · simp [u, smul_smul, mul_inv_cancel₀ hs_pos.ne']
    have hvol_le : volume ({x : EuclideanSpace ℝ (Fin d) | t ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) * volume (unitBall d) := by
      calc volume ({x : EuclideanSpace ℝ (Fin d) | t ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d)
          ≤ volume ((fun y ↦ v + y) '' (s • Bpos)) := measure_mono hsub
        _ = volume (s • Bpos) := by
              rw [image_add_left, measure_preimage_add]
        _ = ENNReal.ofReal (s ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * volume Bpos :=
              Measure.addHaar_smul_of_nonneg volume hs_pos.le Bpos
        _ = ENNReal.ofReal (s ^ d) * ((2 : ℝ≥0∞)⁻¹ * volume (unitBall d)) := by
              rw [finrank_euclideanSpace_fin, volume_halfBall d hd]
        _ = (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (s ^ d)) * volume (unitBall d) := by
              have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                  show ENNReal.ofReal 2 = 2 by norm_num, one_div]
              rw [hhalf]; ring
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) * volume (unitBall d) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 2
              have hsd : s ^ d = (1 - t ^ 2) ^ ((d : ℝ) / 2) := by
                rw [← Real.rpow_natCast, show s = (1 - t ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
                  ← Real.rpow_mul h1t.le]
                congr 1; ring
              rw [hsd]
    simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_unitBall d)]
    calc (volume (unitBall d))⁻¹ *
          volume ({x : EuclideanSpace ℝ (Fin d) | t ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d)
        ≤ (volume (unitBall d))⁻¹ *
            (ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) * volume (unitBall d)) := by
            gcongr
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) *
            ((volume (unitBall d))⁻¹ * volume (unitBall d)) := by ring
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) := by
            rw [ENNReal.inv_mul_cancel (unitBall_vol_ne_zero d) (unitBall_vol_ne_top d), mul_one]

private lemma cdf_lower_bound_cap (d : ℕ) (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2) ≤
      (uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < t}).toReal := by
  have := isProbabilityMeasure_uniformBallMeasure d
  have hadd := uniformBallMeasure_lt_add_gt d hd t
  rw [← uniformBallMeasure_ge_eq_gt d hd t] at hadd
  have h1 : (uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < t}).toReal +
      (uniformBallMeasure d {x | t ≤ x.ofLp ⟨0, hd⟩}).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd, ENNReal.toReal_one]
  have hcap := cap_measure_le d hd ht0 ht1
  have hcap_real : (uniformBallMeasure d {x | t ≤ x.ofLp ⟨0, hd⟩}).toReal ≤
      (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by nlinarith) _)
    calc (uniformBallMeasure d {x | t ≤ x.ofLp ⟨0, hd⟩}).toReal
        ≤ (ENNReal.ofReal ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
      _ = (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2) := ENNReal.toReal_ofReal hnn
  linarith

private lemma cdf_lower_bound_linear (d : ℕ) (hd : 0 < d) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 + b) / 2 ≤ (uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}).toReal := by
  have := isProbabilityMeasure_uniformBallMeasure d
  let Bpos : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | 0 ≤ x.ofLp ⟨0, hd⟩} ∩ unitBall d
  let Bneg : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x.ofLp ⟨0, hd⟩ < 0} ∩ unitBall d
  let Sslab : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | 0 ≤ x.ofLp ⟨0, hd⟩ ∧ x.ofLp ⟨0, hd⟩ ≤ b} ∩ unitBall d
  -- Define diagonal scaling A(x)_0 = b * x_0, A(x)_j = x_j for j ≠ 0
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j = ⟨0, hd⟩ then b * x.ofLp j else x.ofLp j)
      map_add' := fun x y ↦ by
        ext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj, mul_add]
      map_smul' := fun c x ↦ by
        ext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]; ring }
  have hdetA : LinearMap.det A = b := by
    let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    have hmat : LinearMap.toMatrix B B A =
        Matrix.diagonal (fun j : Fin d ↦ if j = ⟨0, hd⟩ then b else (1 : ℝ)) := by
      ext i j
      simp only [LinearMap.toMatrix_apply, B, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, Matrix.diagonal_apply]
      dsimp only [A]
      by_cases hi : i = ⟨0, hd⟩ <;> by_cases hij : i = j <;>
        simp [hi, hij, PiLp.single_apply, eq_comm]
    rw [hmat, Matrix.det_diagonal]
    simp
  have hA_sub : A '' Bpos ⊆ Sslab := by
    rintro _ ⟨x, ⟨hx0, hxb⟩, rfl⟩
    have hnorm : ‖x‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall] using hxb
    have hx_le : x.ofLp ⟨0, hd⟩ ≤ 1 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le x ⟨0, hd⟩).trans hnorm)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [A, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      exact mul_nonneg hb0 hx0
    · simp only [A, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      nlinarith
    · simp only [unitBall, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
        by_cases hj : j = ⟨0, hd⟩
        · simp only [hj, ↓reduceIte, mul_pow]
          have hb_sq : b ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (x.ofLp ⟨0, hd⟩)]
        · simp [hj]
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      nlinarith [norm_nonneg (A x)]
  have hslab_vol : ENNReal.ofReal (b / 2) * volume (unitBall d) ≤ volume Sslab := by
    calc ENNReal.ofReal (b / 2) * volume (unitBall d)
        = ENNReal.ofReal |LinearMap.det A| * ((2 : ℝ≥0∞)⁻¹ * volume (unitBall d)) := by
            rw [hdetA, abs_of_nonneg hb0]
            have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                show ENNReal.ofReal 2 = 2 by norm_num, one_div]
            rw [← mul_assoc, hhalf, ← ENNReal.ofReal_mul hb0]
            congr 2; ring
      _ = ENNReal.ofReal |LinearMap.det A| * volume Bpos := by rw [volume_halfBall d hd]
      _ = volume (A '' Bpos) := (Measure.addHaar_image_linearMap volume A Bpos).symm
      _ ≤ volume Sslab := measure_mono hA_sub
  -- Combine Bneg (measure 1/2) and Sslab \ hyperplane b (measure ≥ b/2)
  have hneg_vol : volume Bneg = (2 : ℝ≥0∞)⁻¹ * volume (unitBall d) := by
    have hsmul : (-1 : ℝ) • Bneg =
        {x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d := by
      ext x
      simp only [mem_smul_set, Bneg, mem_inter_iff, mem_ofPred_eq, unitBall, Metric.mem_closedBall,
        dist_zero_right]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        exact ⟨by simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith,
          by simpa [norm_smul] using hy2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨(-1 : ℝ) • x,
          ⟨by simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul]; linarith,
            by simpa [norm_smul] using hx2⟩,
          by simp⟩
    have hgt : volume ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) =
        volume Bpos := by
      have hu : Bpos = (hyperplane d hd 0 ∩ unitBall d) ∪
          ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) := by
        ext x; simp [Bpos, hyperplane, le_iff_eq_or_lt, eq_comm, or_and_right]
      have hd0 : Disjoint (hyperplane d hd 0 ∩ unitBall d)
          ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt hx2.1 hx1.1.symm
      have hm0 : MeasurableSet ({x : EuclideanSpace ℝ (Fin d) | 0 < x.ofLp ⟨0, hd⟩} ∩ unitBall d) :=
        (measurableSet_lt measurable_const (measurable_coord0 d hd)).inter
          (measurableSet_unitBall d)
      rw [hu, measure_union hd0 hm0,
        measure_mono_null inter_subset_left (volume_hyperplane_eq_zero d hd 0), zero_add]
    rw [← volume_neg_set, hsmul, hgt, volume_halfBall d hd]
  have hle_eq : volume ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ ≤ b} ∩ unitBall d) =
      volume ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) := by
    have hu : {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ ≤ b} ∩ unitBall d =
        (hyperplane d hd b ∩ unitBall d) ∪
        ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) := by
      ext x; simp [hyperplane, le_iff_eq_or_lt, or_and_right]
    have hd0 : Disjoint (hyperplane d hd b ∩ unitBall d)
        ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ ne_of_lt hx2.1 hx1.1
    have hm0 : MeasurableSet ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) :=
      (measurableSet_lt (measurable_coord0 d hd) measurable_const).inter
        (measurableSet_unitBall d)
    rw [hu, measure_union hd0 hm0,
      measure_mono_null inter_subset_left (volume_hyperplane_eq_zero d hd b), zero_add]
  have hsub_le : Bneg ∪ Sslab ⊆ {x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ ≤ b} ∩ unitBall d := by
    rintro x (⟨hx0, hxb⟩ | ⟨⟨_, hxb'⟩, hxb⟩)
    · exact ⟨le_trans hx0.le hb0, hxb⟩
    · exact ⟨hxb', hxb⟩
  have hdisj : Disjoint Bneg Sslab :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2.1.1 hx1.1
  have hSslab_m : MeasurableSet Sslab :=
    ((measurableSet_le measurable_const (measurable_coord0 d hd)).inter
      (measurableSet_le (measurable_coord0 d hd) measurable_const)).inter
      (measurableSet_unitBall d)
  have hvol_ge : ENNReal.ofReal ((1 + b) / 2) * volume (unitBall d) ≤
      volume ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) := by
    rw [← hle_eq]
    have hsum_eq : ENNReal.ofReal ((1 + b) / 2) = (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (b / 2) := by
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
          show ENNReal.ofReal 2 = 2 by norm_num, one_div]
      rw [hhalf, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1; ring
    calc ENNReal.ofReal ((1 + b) / 2) * volume (unitBall d)
        = (2 : ℝ≥0∞)⁻¹ * volume (unitBall d) + ENNReal.ofReal (b / 2) * volume (unitBall d) := by
            rw [hsum_eq, add_mul]
      _ ≤ volume Bneg + volume Sslab := by rw [hneg_vol]; gcongr
      _ = volume (Bneg ∪ Sslab) := (measure_union hdisj hSslab_m).symm
      _ ≤ volume ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ ≤ b} ∩ unitBall d) :=
            measure_mono hsub_le
  have hmeas_ge : ENNReal.ofReal ((1 + b) / 2) ≤
      uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b} := by
    simp only [uniformBallMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_unitBall d)]
    calc ENNReal.ofReal ((1 + b) / 2)
        = ENNReal.ofReal ((1 + b) / 2) * ((volume (unitBall d))⁻¹ * volume (unitBall d)) := by
            rw [ENNReal.inv_mul_cancel (unitBall_vol_ne_zero d) (unitBall_vol_ne_top d), mul_one]
      _ = (volume (unitBall d))⁻¹ * (ENNReal.ofReal ((1 + b) / 2) * volume (unitBall d)) := by ring
      _ ≤ (volume (unitBall d))⁻¹ *
            volume ({x : EuclideanSpace ℝ (Fin d) | x.ofLp ⟨0, hd⟩ < b} ∩ unitBall d) := by
            gcongr
  calc (1 + b) / 2
      = (ENNReal.ofReal ((1 + b) / 2)).toReal := (ENNReal.toReal_ofReal (by linarith)).symm
    _ ≤ (uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge

/-! ### Algebraic helpers for Parts 2, 3, 4 -/

private lemma bernoulli_sub {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hmul : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1u
    rw [pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)]

private lemma pow_add_one_sub_pow_mono {n : ℕ} {u v : ℝ}
    (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    u ^ n + (1 - u) ^ n ≤ v ^ n + (1 - v) ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    let f : ℝ → ℝ := fun x ↦ x ^ (k + 1) + (1 - x) ^ (k + 1)
    have hderiv : ∀ x : ℝ, HasDerivAt f (((k + 1 : ℕ) : ℝ) * (x ^ k - (1 - x) ^ k)) x := by
      intro x
      have h1 := hasDerivAt_pow (k + 1) x
      have h2 := (hasDerivAt_pow (k + 1) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
      have h3 := h1.add h2
      refine h3.congr_deriv ?_
      simp only [Nat.add_sub_cancel, mul_neg, mul_one]
      ring
    have hmono : MonotoneOn f (Icc (1 / 2 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [(hderiv x).deriv]
      have hx' : 1 / 2 ≤ x := (interior_subset hx).1
      have hx1 : x ≤ 1 := (interior_subset hx).2
      have h1x : 0 ≤ 1 - x := by linarith
      have hle : 1 - x ≤ x := by linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ h1x hle k))
    exact hmono ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv

end OMA.S_mo_383289

theorem OMA.solution : type_of% @OMA.S_mo_383289.main := by
  intro d hd n hn
  open OMA.S_mo_383289 in
  have := isProbabilityMeasure_uniformBallMeasure d
  let f : ℝ → ℝ := fun b ↦ (uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}).toReal
  have hf_mono : Monotone f := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx ↦ lt_of_lt_of_le hx hab)
  have hf_nonneg : ∀ b, 0 ≤ f b := fun _ ↦ ENNReal.toReal_nonneg
  have hf_le_one : ∀ b, f b ≤ 1 := fun b ↦ by
    have : uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b} ≤ 1 := prob_le_one
    exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
  have hf_int : IntegrableOn (fun b ↦ (f b) ^ n) (Icc (-1 : ℝ) 1) := by
    refine IntegrableOn.mono_set (t := Icc (-1 : ℝ) 1) ?_ subset_rfl
    refine Measure.integrableOn_of_bounded (by rw [volume_Icc_neg_one_one]; exact ENNReal.ofNat_ne_top)
      (hf_mono.measurable.pow_const n).aestronglyMeasurable (M := 1) ?_
    filter_upwards with b
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf_nonneg b) n)]
    exact pow_le_one₀ (hf_nonneg b) (hf_le_one b)
  -- Part 1
  have hpart1 : expectedRejectionProb d hd n = ∫ b in Icc (-1 : ℝ) 1, (f b) ^ n :=
    expectedRejectionProb_eq_integral d hd n hn
  -- Part 2
  have hpart2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * (1 - (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) ^ n ≤
        expectedRejectionProb d hd n := by
    intro t ht0 ht1
    rw [hpart1]
    set c : ℝ := 1 - (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)
    have hc_nonneg : 0 ≤ c := by
      have h1 : (1 - t ^ 2) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by nlinarith) (by nlinarith) (by positivity)
      dsimp only [c]; linarith
    have hsub : Icc t 1 ⊆ Icc (-1 : ℝ) 1 := fun b hb ↦ ⟨by linarith [hb.1], hb.2⟩
    have hmono_int : ∫ b in Icc t 1, (f b) ^ n ≤ ∫ b in Icc (-1 : ℝ) 1, (f b) ^ n :=
      setIntegral_mono_set hf_int (ae_of_all _ fun b ↦ pow_nonneg (hf_nonneg b) n)
        (ae_of_all _ hsub)
    have hpt_le : ∀ b ∈ Icc t 1, c ^ n ≤ (f b) ^ n := fun b hb ↦
      pow_le_pow_left₀ hc_nonneg ((cdf_lower_bound_cap d hd ht0 ht1).trans (hf_mono hb.1)) n
    have hconst_int : ∫ _ in Icc t 1, c ^ n = (1 - t) * c ^ n := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
    calc (1 - t) * c ^ n
        = ∫ _ in Icc t 1, c ^ n := hconst_int.symm
      _ ≤ ∫ b in Icc t 1, (f b) ^ n :=
          setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hf_int.mono_set hsub) measurableSet_Icc hpt_le
      _ ≤ ∫ b in Icc (-1 : ℝ) 1, (f b) ^ n := hmono_int
  refine ⟨hpart1, hpart2, ?_, ?_, ?_⟩
  · -- Part 3a: general p ∈ (0, 1)
    intro p hp0 hp1 hR
    set t : ℝ := (1 - p) / 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith
    have h2 := (hpart2 t ht0 ht1).trans hR
    set x : ℝ := (1 - p) ^ 2 / 4
    have hx_eq : 1 - t ^ 2 = 1 - x := by dsimp only [t, x]; ring
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have h1x_pos : 0 < 1 - x := by
      have : (1 - p) ^ 2 < 1 := by nlinarith
      dsimp only [x]; linarith
    set u : ℝ := (1 / 2 : ℝ) * (1 - x) ^ ((d : ℝ) / 2)
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu1 : u ≤ 1 := by
      have hle : (1 - x) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one h1x_pos.le (by linarith) (by positivity)
      dsimp only [u]; linarith
    have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := bernoulli_sub hu1 n
    have h1t : 1 - t = (1 + p) / 2 := by dsimp only [t]; ring
    rw [hx_eq, h1t] at h2
    have h3 : ((1 + p) / 2) * (1 - (n : ℝ) * u) ≤ p :=
      (mul_le_mul_of_nonneg_left hbern (by linarith)).trans h2
    have hnu : (1 - p) / (1 + p) ≤ (n : ℝ) * u := by
      have h1p : 0 < 1 + p := by linarith
      rw [div_le_iff₀ h1p]
      nlinarith
    have hpow_pos : 0 < (1 - x) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h1x_pos _
    have hfirst : (2 * (1 - p) / (1 + p)) * (1 - x) ^ (-(d : ℝ) / 2) ≤ (n : ℝ) := by
      rw [neg_div, Real.rpow_neg h1x_pos.le]
      rw [mul_inv_le_iff₀ hpow_pos]
      dsimp only [u] at hnu
      have h1p : 0 < 1 + p := by linarith
      rw [div_le_iff₀ h1p] at hnu ⊢
      nlinarith
    refine ⟨hfirst, ?_⟩
    have hexp_le : Real.exp ((d : ℝ) * (1 - p) ^ 2 / 8) ≤ (1 - x) ^ (-(d : ℝ) / 2) := by
      have h1x_le_exp : 1 - x ≤ Real.exp (-x) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
      have hpow_le : (1 - x) ^ ((d : ℝ) / 2) ≤ (Real.exp (-x)) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow h1x_pos.le h1x_le_exp (by positivity)
      rw [← Real.exp_mul] at hpow_le
      have hexp_eq : Real.exp ((d : ℝ) * (1 - p) ^ 2 / 8) =
          (Real.exp (-x * ((d : ℝ) / 2)))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1; dsimp only [x]; ring
      rw [hexp_eq, neg_div, Real.rpow_neg h1x_pos.le]
      exact inv_anti₀ hpow_pos hpow_le
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hfirst
  · -- Part 3b: small p ∈ (0, 1/2)
    intro p hp0 hp12 hR
    set t : ℝ := 1 - 2 * p
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith
    have h2 := (hpart2 t ht0 ht1).trans hR
    have h1t : 1 - t = 2 * p := by dsimp only [t]; ring
    have h1tsq : 1 - t ^ 2 = 4 * p * (1 - p) := by dsimp only [t]; ring
    rw [h1t, h1tsq] at h2
    have h4p_pos : 0 < 4 * p * (1 - p) := by nlinarith
    have h4p_le : 4 * p * (1 - p) ≤ 1 := by nlinarith
    set u : ℝ := (1 / 2 : ℝ) * (4 * p * (1 - p)) ^ ((d : ℝ) / 2)
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu1 : u ≤ 1 := by
      have hle : (4 * p * (1 - p)) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one h4p_pos.le h4p_le (by positivity)
      dsimp only [u]; linarith
    have hbern := bernoulli_sub hu1 n
    have h3 : (2 * p) * (1 - (n : ℝ) * u) ≤ p :=
      (mul_le_mul_of_nonneg_left hbern (by linarith)).trans h2
    have hnu : 1 / 2 ≤ (n : ℝ) * u := by nlinarith
    have hpow_pos : 0 < (4 * p * (1 - p)) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h4p_pos _
    have hfirst : (4 * p * (1 - p)) ^ (-(d : ℝ) / 2) ≤ (n : ℝ) := by
      rw [neg_div, Real.rpow_neg h4p_pos.le, inv_le_iff_one_le_mul₀' hpow_pos]
      dsimp only [u] at hnu
      linarith
    refine ⟨hfirst, ?_⟩
    have hmono_p : (4 * p) ^ (-(d : ℝ) / 2) ≤ (4 * p * (1 - p)) ^ (-(d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg h4p_pos.le]
      exact inv_anti₀ hpow_pos
        (Real.rpow_le_rpow h4p_pos.le (by nlinarith) (by positivity))
    exact hmono_p.trans hfirst
  · -- Part 4: impossibility for p(n) = 1/n when 2 ≤ n
    intro hn2
    have hsym_f : ∀ b : ℝ, f (-b) = 1 - f b := by
      intro b
      have hadd := uniformBallMeasure_lt_add_gt d hd b
      rw [uniformBallMeasure_gt_eq_lt_neg d hd b] at hadd
      have hreal : f b + f (-b) = 1 := by
        dsimp only [f]
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd, ENNReal.toReal_one]
      linarith
    have hsplit : ∫ b in Icc (-1 : ℝ) 1, (f b) ^ n =
        ∫ b in Icc (0 : ℝ) 1, ((f b) ^ n + (1 - f b) ^ n) := by
      have hunion : Icc (-1 : ℝ) 1 = Ico (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := by
        ext x; simp only [mem_Icc, mem_union, mem_Ico]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_or_ge x 0 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      have hdisj : Disjoint (Ico (-1 : ℝ) 0) (Icc (0 : ℝ) 1) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.2
      have h1 : IntegrableOn (fun b ↦ (f b) ^ n) (Ico (-1 : ℝ) 0) :=
        hf_int.mono_set (fun x hx ↦ ⟨hx.1, hx.2.le.trans zero_le_one⟩)
      have h2 : IntegrableOn (fun b ↦ (f b) ^ n) (Icc (0 : ℝ) 1) :=
        hf_int.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
      rw [hunion, setIntegral_union hdisj measurableSet_Icc h1 h2]
      have hneg_int : ∫ b in Ico (-1 : ℝ) 0, (f b) ^ n =
          ∫ b in Icc (0 : ℝ) 1, (1 - f b) ^ n := by
        rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
        have h1' : ∫ b in Ioc (-1 : ℝ) 0, (f b) ^ n = ∫ b in (-1 : ℝ)..0, (f b) ^ n :=
          (intervalIntegral.integral_of_le (by norm_num)).symm
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun b ↦ (f b) ^ n)
        simp only [neg_zero, hsym_f] at hcomp
        rw [h1', ← hcomp, intervalIntegral.integral_of_le (by norm_num),
          integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
      have h3 : IntegrableOn (fun b ↦ (1 - f b) ^ n) (Icc (0 : ℝ) 1) := by
        refine Measure.integrableOn_of_bounded (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          ((measurable_const.sub hf_mono.measurable).pow_const n).aestronglyMeasurable (M := 1) ?_
        filter_upwards with b
        have h0 : 0 ≤ 1 - f b := sub_nonneg.mpr (hf_le_one b)
        have hle : 1 - f b ≤ 1 := by linarith [hf_nonneg b]
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
        exact pow_le_one₀ h0 hle
      rw [hneg_int, add_comm, ← integral_add h2 h3]
    have hpoly_int : ∫ b in Icc (0 : ℝ) 1, (((1 + b) / 2) ^ n + ((1 - b) / 2) ^ n) =
        2 / ((n : ℝ) + 1) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      let G : ℝ → ℝ := fun b ↦
        (2 / ((n : ℝ) + 1)) * (((1 + b) / 2) ^ (n + 1) - ((1 - b) / 2) ^ (n + 1))
      have hG : ∀ b ∈ uIcc (0 : ℝ) 1,
          HasDerivAt G (((1 + b) / 2) ^ n + ((1 - b) / 2) ^ n) b := by
        intro b _
        have h1 := ((hasDerivAt_id b).const_add (1 : ℝ)).div_const 2
        have h2 := ((hasDerivAt_id b).const_sub (1 : ℝ)).div_const 2
        have h3 := (hasDerivAt_pow (n + 1) ((1 + b) / 2)).comp b h1
        have h4 := (hasDerivAt_pow (n + 1) ((1 - b) / 2)).comp b h2
        have h5 := (h3.sub h4).const_mul (2 / ((n : ℝ) + 1))
        refine h5.congr_deriv ?_
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [hn1]
        ring
      have hcont : Continuous (fun b : ℝ ↦ ((1 + b) / 2) ^ n + ((1 - b) / 2) ^ n) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
      dsimp only [G]
      have h0 : ((1 + (1 : ℝ)) / 2) ^ (n + 1) = 1 := by norm_num
      have h1' : ((1 - (1 : ℝ)) / 2) ^ (n + 1) = 0 := by simp
      rw [h0, h1']
      ring
    have hge : 2 / ((n : ℝ) + 1) ≤ expectedRejectionProb d hd n := by
      rw [hpart1, hsplit, ← hpoly_int]
      have hint_lhs : IntegrableOn (fun b : ℝ ↦ ((1 + b) / 2) ^ n + ((1 - b) / 2) ^ n)
          (Icc (0 : ℝ) 1) :=
        (by fun_prop : Continuous fun b : ℝ ↦ ((1 + b) / 2) ^ n + ((1 - b) / 2) ^ n).integrableOn_Icc
      have hint_rhs : IntegrableOn (fun b : ℝ ↦ (f b) ^ n + (1 - f b) ^ n) (Icc (0 : ℝ) 1) := by
        refine IntegrableOn.add (hf_int.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)) ?_
        refine Measure.integrableOn_of_bounded (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          ((measurable_const.sub hf_mono.measurable).pow_const n).aestronglyMeasurable (M := 1) ?_
        filter_upwards with b
        have h0 : 0 ≤ 1 - f b := sub_nonneg.mpr (hf_le_one b)
        have hle : 1 - f b ≤ 1 := by linarith [hf_nonneg b]
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
        exact pow_le_one₀ h0 hle
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun b hb ↦ ?_
      have hsub : 1 - (1 + b) / 2 = (1 - b) / 2 := by ring
      rw [← hsub]
      exact pow_add_one_sub_pow_mono (by linarith [hb.1])
        (cdf_lower_bound_linear d hd hb.1 hb.2) (hf_le_one b)
    refine ⟨hge, ?_⟩
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlt : (1 : ℝ) / (n : ℝ) < 2 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact hlt.trans_le hge
