import OMAStatements.S_mo_123556

namespace OMA.P_mo_123556

open MeasureTheory ProbabilityTheory OMA.S_mo_123556
open scoped RealInnerProductSpace

private lemma hull_nonempty {d N : ℕ} (hN : 0 < N) (X : Sample d N) : (hull X).Nonempty := by
  let i₀ : Fin N := ⟨0, hN⟩
  let w₀ : Fin N → ℝ := fun i => if i = i₀ then 1 else 0
  have hw₀ : w₀ ∈ stdSimplex ℝ (Fin N) := by
    refine ⟨fun i => by dsimp [w₀]; split_ifs <;> norm_num, ?_⟩
    simp [w₀]
  exact ⟨barycenter X w₀, Set.mem_image_of_mem _ hw₀⟩

private lemma barycenter_mem_hull_single {d N : ℕ} (hN : 0 < N) (X : Sample d N) :
    X ⟨1, Nat.succ_lt_succ hN⟩ ∈ hull X := by
  let i₀ : Fin N := ⟨0, hN⟩
  let w₀ : Fin N → ℝ := fun i => if i = i₀ then 1 else 0
  have hw₀ : w₀ ∈ stdSimplex ℝ (Fin N) := by
    refine ⟨fun i => by dsimp [w₀]; split_ifs <;> norm_num, ?_⟩
    simp [w₀]
  refine ⟨w₀, hw₀, ?_⟩
  simp only [barycenter, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, w₀]
  rw [Finset.sum_eq_single i₀]
  · simp [i₀, Fin.succ]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma hullDist_lipschitz {d N : ℕ} (hN : 0 < N) (shift : Vec d) (X Y : Sample d N) :
    |hullDist X shift - hullDist Y shift| ≤ 2 * dist X Y := by
  have hstep : ∀ A B : Sample d N, hullDist B shift ≤ hullDist A shift + 2 * dist A B := by
    intro A B
    have hne : (hull A).Nonempty := hull_nonempty hN A
    rw [← sub_le_iff_le_add]
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hbw : dist (barycenter A w) (barycenter B w) ≤ dist A B := by
      rw [dist_eq_norm]
      have hsub : barycenter A w - barycenter B w =
          ∑ i : Fin N, w i • (A i.succ - B i.succ) := by
        simp only [barycenter, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      calc ‖∑ i : Fin N, w i • (A i.succ - B i.succ)‖
          ≤ ∑ i : Fin N, ‖w i • (A i.succ - B i.succ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, w i * dist (A i.succ) (B i.succ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hw.1 i), dist_eq_norm]
        _ ≤ ∑ i : Fin N, w i * dist A B := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (dist_le_pi_dist A B i.succ) (hw.1 i)
        _ = (∑ i : Fin N, w i) * dist A B := by rw [Finset.sum_mul]
        _ = dist A B := by rw [hw.2, one_mul]
    have hmem : barycenter B w ∈ hull B := Set.mem_image_of_mem _ hw
    have hinf : hullDist B shift ≤ dist (B 0 + shift) (barycenter B w) :=
      Metric.infDist_le_dist_of_mem hmem
    have h0 : dist (B 0 + shift) (A 0 + shift) ≤ dist A B := by
      rw [dist_add_right, dist_comm]
      exact dist_le_pi_dist A B 0
    have htri : dist (B 0 + shift) (barycenter B w) ≤
        dist (B 0 + shift) (A 0 + shift) + dist (A 0 + shift) (barycenter A w) +
          dist (barycenter A w) (barycenter B w) :=
      dist_triangle4 _ _ _ _
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep Y X, dist_comm X Y], by linarith [hstep X Y]⟩

private lemma continuous_hullDist {d N : ℕ} (hN : 0 < N) (shift : Vec d) :
    Continuous (fun X : Sample d N => hullDist X shift) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  refine ⟨ε / 2, by positivity, fun Y hY => ?_⟩
  rw [Real.dist_eq]
  have h := hullDist_lipschitz hN shift Y X
  linarith

private lemma integrable_hullDist {d N : ℕ} (hN : 0 < N) (cov : Matrix (Fin d) (Fin d) ℝ)
    (shift : Vec d) : Integrable (fun X => hullDist X shift) (joint N cov) := by
  have hcont : Continuous (fun X : Sample d N => hullDist X shift) := continuous_hullDist hN shift
  have h0 : Integrable (fun X : Sample d N => ‖X 0‖) (joint N cov) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov) (0 : Fin (N + 1))
    have hi : Integrable (fun v : Vec d => ‖v‖) (multivariateGaussian (0 : Vec d) cov) :=
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : Vec d) cov)).norm
    rw [← hmp.map_eq] at hi
    exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hi
  have h1 : Integrable (fun X : Sample d N => ‖X ⟨1, Nat.succ_lt_succ hN⟩‖) (joint N cov) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov) ⟨1, Nat.succ_lt_succ hN⟩
    have hi : Integrable (fun v : Vec d => ‖v‖) (multivariateGaussian (0 : Vec d) cov) :=
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : Vec d) cov)).norm
    rw [← hmp.map_eq] at hi
    exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hi
  have : IsFiniteMeasure (joint N cov) := ⟨by simp [joint]⟩
  have hc : Integrable (fun _ : Sample d N => ‖shift‖) (joint N cov) := integrable_const ‖shift‖
  have hbound : Integrable (fun X : Sample d N => ‖X 0‖ + ‖shift‖ + ‖X ⟨1, Nat.succ_lt_succ hN⟩‖)
      (joint N cov) :=
    (h0.add hc).add h1
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with X
  have hnn : 0 ≤ hullDist X shift := Metric.infDist_nonneg
  rw [Real.norm_of_nonneg hnn]
  have hle : hullDist X shift ≤ dist (X 0 + shift) (X ⟨1, Nat.succ_lt_succ hN⟩) :=
    Metric.infDist_le_dist_of_mem (barycenter_mem_hull_single hN X)
  have hnorm : dist (X 0 + shift) (X ⟨1, Nat.succ_lt_succ hN⟩) ≤
      ‖X 0‖ + ‖shift‖ + ‖X ⟨1, Nat.succ_lt_succ hN⟩‖ := by
    rw [dist_eq_norm]
    calc ‖X 0 + shift - X ⟨1, Nat.succ_lt_succ hN⟩‖
        ≤ ‖X 0 + shift‖ + ‖X ⟨1, Nat.succ_lt_succ hN⟩‖ := norm_sub_le _ _
      _ ≤ ‖X 0‖ + ‖shift‖ + ‖X ⟨1, Nat.succ_lt_succ hN⟩‖ := by gcongr; exact norm_add_le _ _
  exact hle.trans hnorm

private lemma measurePreserving_neg_multivariateGaussian {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (hcov : cov.PosDef) :
    MeasurePreserving (fun v : Vec d => -v)
      (multivariateGaussian (0 : Vec d) cov) (multivariateGaussian (0 : Vec d) cov) where
  measurable := measurable_neg
  map_eq := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map measurable_neg.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    have h1 : (fun v : Vec d => Complex.exp ((⟪-v, t⟫ : ℂ) * Complex.I)) =
        fun v : Vec d => Complex.exp ((⟪v, -t⟫ : ℂ) * Complex.I) := by
      ext v
      simp [inner_neg_left, inner_neg_right]
    rw [h1, ← charFun_apply, charFun_multivariateGaussian hcov.posSemidef (-t),
      charFun_multivariateGaussian hcov.posSemidef t]
    simp [Matrix.mulVec_neg, dotProduct_neg]

private lemma measurePreserving_neg_joint {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : cov.PosDef) :
    MeasurePreserving (fun X : Sample d N => -X) (joint N cov) (joint N cov) where
  measurable := measurable_neg
  map_eq := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
    have hpre : (fun X : Sample d N => -X) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i => (fun v : Vec d => -v) ⁻¹' s i) := by
      ext X
      simp
    rw [hpre, joint, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmp := (measurePreserving_neg_multivariateGaussian cov hcov).measure_preimage
      (hs i).nullMeasurableSet
    exact hmp

private lemma hullDist_neg {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    hullDist (-X) (-shift) = hullDist X shift := by
  have hne : (hull X).Nonempty := hull_nonempty hN X
  have hne_neg : (hull (-X)).Nonempty := hull_nonempty hN (-X)
  have hbary_neg : ∀ w, barycenter (-X) w = -barycenter X w := by
    intro w
    simp [barycenter, Finset.sum_neg_distrib]
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hmem : barycenter (-X) w ∈ hull (-X) := Set.mem_image_of_mem _ hw
    have hle := Metric.infDist_le_dist_of_mem (x := (-X) 0 + (-shift)) hmem
    rw [hbary_neg] at hle
    have hdist : dist ((-X) 0 + -shift) (-barycenter X w) = dist (X 0 + shift) (barycenter X w) := by
      rw [Pi.neg_apply, ← neg_add, dist_neg_neg]
    rwa [hdist] at hle
  · refine (Metric.le_infDist hne_neg).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hmem : barycenter X w ∈ hull X := Set.mem_image_of_mem _ hw
    have hle := Metric.infDist_le_dist_of_mem (x := X 0 + shift) hmem
    rw [hbary_neg]
    have hdist : dist ((-X) 0 + -shift) (-barycenter X w) = dist (X 0 + shift) (barycenter X w) := by
      rw [Pi.neg_apply, ← neg_add, dist_neg_neg]
    rwa [hdist]

private lemma hullDist_convex_avg {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    2 * hullDist X 0 ≤ hullDist X shift + hullDist X (-shift) := by
  have hne : (hull X).Nonempty := hull_nonempty hN X
  have hstep1 : ∀ u ∈ hull X, 2 * hullDist X 0 - dist (X 0 + shift) u ≤ hullDist X (-shift) := by
    intro u hu
    rcases hu with ⟨w₁, hw₁, rfl⟩
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨w₂, hw₂, rfl⟩
    have hw_mid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ stdSimplex ℝ (Fin N) :=
      (convex_stdSimplex ℝ (Fin N)) hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)
    have hmid_mem : barycenter X ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ∈ hull X :=
      Set.mem_image_of_mem _ hw_mid
    have hmid_eq : barycenter X ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) =
        (1 / 2 : ℝ) • (barycenter X w₁ + barycenter X w₂) := by
      rw [map_add, map_smul, map_smul, smul_add]
    have hle := Metric.infDist_le_dist_of_mem (x := X 0 + 0) hmid_mem
    rw [hmid_eq, add_zero] at hle
    have hnorm2 : 2 * dist (X 0) ((1 / 2 : ℝ) • (barycenter X w₁ + barycenter X w₂)) =
        ‖(X 0 + shift - barycenter X w₁) + (X 0 + -shift - barycenter X w₂)‖ := by
      rw [dist_eq_norm, show (2 : ℝ) = ‖(2 : ℝ)‖ by norm_num, ← norm_smul, smul_sub, smul_smul]
      norm_num
      congr 1
      rw [two_smul]
      abel
    have htri : ‖(X 0 + shift - barycenter X w₁) + (X 0 + -shift - barycenter X w₂)‖ ≤
        dist (X 0 + shift) (barycenter X w₁) + dist (X 0 + -shift) (barycenter X w₂) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_add_le _ _
    dsimp [hullDist]
    rw [add_zero]
    linarith
  have hstep2 : ∀ u ∈ hull X, 2 * hullDist X 0 - hullDist X (-shift) ≤ dist (X 0 + shift) u := by
    intro u hu
    linarith [hstep1 u hu]
  have hfinal := (Metric.le_infDist hne).mpr hstep2
  dsimp [hullDist] at hfinal ⊢
  linarith

theorem solution :
    ∀ (d N : ℕ), 0 < d → 0 < N →
      ∀ (cov : Matrix (Fin d) (Fin d) ℝ), cov.PosDef → ∀ shift : Vec d,
        Integrable (fun X => hullDist X 0) (joint N cov) ∧
        Integrable (fun X => hullDist X shift) (joint N cov) ∧
        (∫ X, hullDist X 0 ∂(joint N cov)) ≤ (∫ X, hullDist X shift ∂(joint N cov)) := by
  intro d N _ hN cov hcov shift
  have hint0 : Integrable (fun X => hullDist X 0) (joint N cov) := integrable_hullDist hN cov 0
  have hint_pos : Integrable (fun X => hullDist X shift) (joint N cov) :=
    integrable_hullDist hN cov shift
  have hint_neg : Integrable (fun X => hullDist X (-shift)) (joint N cov) :=
    integrable_hullDist hN cov (-shift)
  refine ⟨hint0, hint_pos, ?_⟩
  have hmp := measurePreserving_neg_joint (N := N) cov hcov
  have hsymm : ∫ X, hullDist X (-shift) ∂(joint N cov) = ∫ X, hullDist X shift ∂(joint N cov) := by
    have hemb : MeasurableEmbedding (fun X : Sample d N => -X) :=
      (Homeomorph.neg (Sample d N)).measurableEmbedding
    have hcomp := hmp.integral_comp hemb (fun X => hullDist X (-shift))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    exact hullDist_neg hN X shift
  have hint_mono :
      ∫ X, 2 * hullDist X 0 ∂(joint N cov) ≤
        ∫ X, (hullDist X shift + hullDist X (-shift)) ∂(joint N cov) :=
    integral_mono (hint0.const_mul 2) (hint_pos.add hint_neg) (fun X => hullDist_convex_avg hN X shift)
  rw [integral_const_mul, integral_add hint_pos hint_neg, hsymm] at hint_mono
  linarith

end OMA.P_mo_123556

theorem OMA.solution : type_of% @OMA.S_mo_123556.main := OMA.P_mo_123556.solution
