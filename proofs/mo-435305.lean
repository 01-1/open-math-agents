import OMAStatements.S_mo_435305
import Mathlib

open OMA.S_mo_435305
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace OMA_mo_435305_Proof

private noncomputable def ψBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def χBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (8 * ((k : ℝ) + 1)), 1 / (4 * ((k : ℝ) + 1)), by positivity, by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith⟩

private noncomputable def uVal (p : Plane) : ℝ :=
  if 0 < p.2 then ψBump p.1 else 0

private noncomputable def uDx (p : Plane) : ℝ :=
  if 0 < p.2 then deriv (fun x => ψBump x) p.1 else 0

private lemma measurableSet_disk : MeasurableSet disk :=
  (isOpen_lt (by fun_prop : Continuous fun p : Plane => p.1 ^ 2 + p.2 ^ 2) continuous_const).measurableSet

private lemma measurableSet_slitDisk : MeasurableSet slitDisk := by
  have h1 : MeasurableSet {p : Plane | 0 ≤ p.1 ∧ p.2 = 0} :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      (isClosed_eq continuous_snd continuous_const).measurableSet
  exact measurableSet_disk.inter h1.compl

private lemma volume_horiz_zero : volume {p : Plane | p.2 = 0} = 0 := by
  have heq : {p : Plane | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [heq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma disk_ae_eq_slitDisk : (slitDisk : Set Plane) =ᵐ[volume] disk := by
  rw [ae_eq_set]
  constructor
  · exact measure_mono_null (fun p hp => (hp.2 hp.1.1).elim) measure_empty
  · refine measure_mono_null ?_ volume_horiz_zero
    intro p ⟨hpd, hpn⟩
    change p.2 = 0
    by_contra hne
    exact hpn ⟨hpd, fun h => hne h.2⟩

private lemma volume_disk_lt_top : volume disk < ⊤ := by
  have hsub : disk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    change p.1 ^ 2 + p.2 ^ 2 < 1 at hp
    have h1 : p.1 ^ 2 ≤ 1 := by nlinarith
    have h2 : p.2 ^ 2 ≤ 1 := by nlinarith
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  calc volume disk ≤ volume (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := measure_mono hsub
    _ < ⊤ := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma hasDerivAt_fst_slice {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (t, y)) (directionalDerivative (1, 0) φ (x, y)) x := by
  have hdiff : DifferentiableAt ℝ φ (x, y) := (hφ.differentiable (by simp)).differentiableAt
  have hpath : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hpath

private lemma hasDerivAt_snd_slice {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (x, t)) (directionalDerivative (0, 1) φ (x, y)) y := by
  have hdiff : DifferentiableAt ℝ φ (x, y) := (hφ.differentiable (by simp)).differentiableAt
  have hpath : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt y hpath

private lemma zero_of_not_mem_tsupport {φ : Plane → ℝ} {p : Plane} (hp : p ∉ tsupport φ) :
    φ p = 0 :=
  image_eq_zero_of_notMem_tsupport hp

private lemma directionalDerivative_zero_of_not_mem_tsupport {φ : Plane → ℝ} {e p : Plane}
    (hp : p ∉ tsupport φ) : directionalDerivative e φ p = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hev : φ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) (fun q hq => image_eq_zero_of_notMem_tsupport hq)
  unfold directionalDerivative
  rw [hev.fderiv_eq]
  simp

private lemma ψBump_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : ψBump x = 0 := by
  apply ψBump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1 / 4 ≤ |x - 1 / 2|
  rw [abs_of_neg (by linarith)]
  linarith

private lemma uVal_integrableOn : IntegrableOn uVal slitDisk := by
  have hmeas : AEStronglyMeasurable uVal (volume.restrict slitDisk) := by
    have h1 : Measurable uVal := by
      unfold uVal
      exact Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
        (ψBump.continuous.comp continuous_fst).measurable measurable_const
    exact h1.aestronglyMeasurable
  have hfin : volume slitDisk < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hp => hp.1)) volume_disk_lt_top
  have hbound : ∀ᵐ p ∂(volume.restrict slitDisk), ‖uVal p‖ ≤ 1 := by
    refine Filter.Eventually.of_forall (fun p => ?_)
    unfold uVal
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg ψBump.nonneg]
      exact ψBump.le_one
    · simp
  exact IntegrableOn.of_bound hfin hmeas 1 hbound

private lemma uDx_integrableOn : IntegrableOn uDx slitDisk := by
  have hcont_d : Continuous (fun x => deriv (fun t => ψBump t) x) :=
    (ψBump.contDiff (n := 1)).continuous_deriv le_rfl
  have hmeas : AEStronglyMeasurable uDx (volume.restrict slitDisk) := by
    have h1 : Measurable uDx := by
      unfold uDx
      exact Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
        (hcont_d.comp continuous_fst).measurable measurable_const
    exact h1.aestronglyMeasurable
  have hfin : volume slitDisk < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hp => hp.1)) volume_disk_lt_top
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_d.continuousOn
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbound : ∀ᵐ p ∂(volume.restrict slitDisk), ‖uDx p‖ ≤ max C 0 := by
    refine (ae_restrict_mem measurableSet_slitDisk).mono (fun p hp => ?_)
    unfold uDx
    split_ifs
    · have hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1 := by
        have hd : p.1 ^ 2 + p.2 ^ 2 < 1 := hp.1
        exact ⟨by nlinarith, by nlinarith⟩
      exact (hC p.1 hp1).trans (le_max_left _ _)
    · simp [hC0]
  exact IntegrableOn.of_bound hfin hmeas (max C 0) hbound

private lemma continuous_directionalDerivative {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : Plane) :
    Continuous (directionalDerivative e φ) := by
  unfold directionalDerivative
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp h1

private lemma hasCompactSupport_directionalDerivative {φ : Plane → ℝ} {e : Plane}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (directionalDerivative e φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp (fun p hp => ?_)
  by_contra hnot
  exact hp (directionalDerivative_zero_of_not_mem_tsupport hnot)

private lemma integrable_uVal_mul_of_compact {f : Plane → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Integrable (fun p => uVal p * f p) volume := by
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hmeas : AEStronglyMeasurable (fun p => uVal p * f p) volume := by
    have h1 : Measurable uVal :=
      Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
        (ψBump.continuous.comp continuous_fst).measurable measurable_const
    exact h1.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable
  refine hf_int.norm.mono' hmeas (Filter.Eventually.of_forall (fun p => ?_))
  rw [norm_mul]
  have hu : ‖uVal p‖ ≤ 1 := by
    unfold uVal
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg ψBump.nonneg]; exact ψBump.le_one
    · simp
  calc ‖uVal p‖ * ‖f p‖ ≤ 1 * ‖f p‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ‖f p‖ := one_mul _

private lemma integrable_uDx_mul_of_compact {f : Plane → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Integrable (fun p => uDx p * f p) volume := by
  have hcont_d : Continuous (fun x => deriv (fun t => ψBump t) x) :=
    (ψBump.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (1 / 2 : ℝ) (1 / 4)).exists_bound_of_continuousOn
    hcont_d.continuousOn
  have hC_nn : 0 ≤ max C 0 := le_max_right _ _
  have hbound_d : ∀ x : ℝ, ‖deriv (fun t => ψBump t) x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 4)
    · exact (hC x hx).trans (le_max_left _ _)
    · have hnot : x ∉ tsupport (fun t => ψBump t) := by
        rw [ψBump.tsupport_eq]; exact hx
      have hopen : IsOpen (tsupport (fun t => ψBump t))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev : (fun t => ψBump t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hnot) (fun t ht => image_eq_zero_of_notMem_tsupport ht)
      rw [hev.deriv_eq, deriv_const]
      simp [hC_nn]
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hmeas : AEStronglyMeasurable (fun p => uDx p * f p) volume := by
    have h1 : Measurable uDx :=
      Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
        (hcont_d.comp continuous_fst).measurable measurable_const
    exact h1.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable
  refine (hf_int.norm.const_mul (max C 0)).mono' hmeas (Filter.Eventually.of_forall (fun p => ?_))
  rw [norm_mul]
  have hu : ‖uDx p‖ ≤ max C 0 := by
    unfold uDx
    split_ifs
    · exact hbound_d p.1
    · simp [hC_nn]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

private lemma setIntegral_eq_integral_of_tsupport_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {g : α → ℝ} (hzero : ∀ p, p ∉ s → g p = 0) :
    ∫ p in s, g p ∂μ = ∫ p, g p ∂μ := by
  rw [← integral_indicator hs]
  congr 1
  ext p
  by_cases hp : p ∈ s
  · simp [hp]
  · simp [hp, hzero p hp]

private lemma weak_x_u : WeakPartial slitDisk (1, 0) uVal uDx := by
  intro φ hφ hsupp htsupp
  have hdx_cont : Continuous (directionalDerivative (1, 0) φ) :=
    continuous_directionalDerivative hφ (1, 0)
  have hdx_supp : HasCompactSupport (directionalDerivative (1, 0) φ) :=
    hasCompactSupport_directionalDerivative hsupp
  have hL_eq : (∫ p in slitDisk, uVal p * directionalDerivative (1, 0) φ p) =
      ∫ p, uVal p * directionalDerivative (1, 0) φ p :=
    setIntegral_eq_integral_of_tsupport_subset measurableSet_slitDisk (fun p hp => by
      rw [directionalDerivative_zero_of_not_mem_tsupport (fun h => hp (htsupp h)), mul_zero])
  have hR_eq : (∫ p in slitDisk, uDx p * φ p) = ∫ p, uDx p * φ p :=
    setIntegral_eq_integral_of_tsupport_subset measurableSet_slitDisk (fun p hp => by
      rw [zero_of_not_mem_tsupport (fun h => hp (htsupp h)), mul_zero])
  rw [hL_eq, hR_eq]
  have hintL : Integrable (fun p => uVal p * directionalDerivative (1, 0) φ p) volume :=
    integrable_uVal_mul_of_compact hdx_cont hdx_supp
  have hintR : Integrable (fun p => uDx p * φ p) volume :=
    integrable_uDx_mul_of_compact hφ.continuous hsupp
  rw [Measure.volume_eq_prod ℝ ℝ] at hintL hintR ⊢
  rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  by_cases hy : 0 < y
  · have hsum0 : (∫ x : ℝ, uVal (x, y) * directionalDerivative (1, 0) φ (x, y)) +
        (∫ x : ℝ, uDx (x, y) * φ (x, y)) = 0 := by
      have h1 : ∀ x : ℝ, uVal (x, y) * directionalDerivative (1, 0) φ (x, y) +
          uDx (x, y) * φ (x, y) =
          deriv (fun t => ψBump t * φ (t, y)) x := by
        intro x
        have hψ : HasDerivAt (fun t => ψBump t) (deriv (fun t => ψBump t) x) x :=
          ((ψBump.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
        have hφx := hasDerivAt_fst_slice hφ x y
        have hmul : HasDerivAt (fun t => ψBump t * φ (t, y))
            (deriv (fun t => ψBump t) x * φ (x, y) +
              ψBump x * directionalDerivative (1, 0) φ (x, y)) x := hψ.mul hφx
        rw [hmul.deriv]
        simp only [uVal, uDx, hy, ↓reduceIte]
        ring
      have hI1 : Integrable (fun x : ℝ => uVal (x, y) * directionalDerivative (1, 0) φ (x, y)) volume := by
        have hcont : Continuous (fun x : ℝ => uVal (x, y) * directionalDerivative (1, 0) φ (x, y)) := by
          simp only [uVal, hy, ↓reduceIte]
          exact ψBump.continuous.mul (hdx_cont.comp (continuous_id.prodMk continuous_const))
        refine hcont.integrable_of_hasCompactSupport ?_
        exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
          (fun x hx => by
            by_contra hnot
            apply hx
            dsimp only
            have hnd : (x, y) ∉ disk := by
              change ¬ (x ^ 2 + y ^ 2 < 1)
              have hgt : x < -2 ∨ 2 < x := by
                by_contra hall
                push Not at hall
                exact hnot ⟨hall.1, hall.2⟩
              rcases hgt with hlt | hgt <;> nlinarith
            rw [directionalDerivative_zero_of_not_mem_tsupport (fun h => hnd (htsupp h).1), mul_zero])
      have hI2 : Integrable (fun x : ℝ => uDx (x, y) * φ (x, y)) volume := by
        have hcont_d : Continuous (fun x => deriv (fun t => ψBump t) x) :=
          (ψBump.contDiff (n := 1)).continuous_deriv le_rfl
        have hcont : Continuous (fun x : ℝ => uDx (x, y) * φ (x, y)) := by
          simp only [uDx, hy, ↓reduceIte]
          exact hcont_d.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))
        refine hcont.integrable_of_hasCompactSupport ?_
        exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
          (fun x hx => by
            by_contra hnot
            apply hx
            dsimp only
            have hnd : (x, y) ∉ disk := by
              change ¬ (x ^ 2 + y ^ 2 < 1)
              have hgt : x < -2 ∨ 2 < x := by
                by_contra hall
                push Not at hall
                exact hnot ⟨hall.1, hall.2⟩
              rcases hgt with hlt | hgt <;> nlinarith
            rw [zero_of_not_mem_tsupport (fun h => hnd (htsupp h).1), mul_zero])
      rw [← integral_add hI1 hI2]
      simp_rw [h1]
      have hzero_out : ∀ x : ℝ, x ∉ Set.Ioc (-2 : ℝ) 2 → deriv (fun t => ψBump t * φ (t, y)) x = 0 := by
        intro x hx
        rw [← h1 x]
        have hnd : (x, y) ∉ disk := by
          change ¬ (x ^ 2 + y ^ 2 < 1)
          have hgt : x ≤ -2 ∨ 2 < x := by
            by_contra hall
            push Not at hall
            exact hx ⟨hall.1, hall.2⟩
          rcases hgt with hlt | hgt <;> nlinarith
        rw [directionalDerivative_zero_of_not_mem_tsupport (fun h => hnd (htsupp h).1),
            zero_of_not_mem_tsupport (fun h => hnd (htsupp h).1)]
        ring
      have hset : (∫ x : ℝ, deriv (fun t => ψBump t * φ (t, y)) x) =
          ∫ x in Set.Ioc (-2 : ℝ) 2, deriv (fun t => ψBump t * φ (t, y)) x :=
        (setIntegral_eq_integral_of_tsupport_subset measurableSet_Ioc hzero_out).symm
      rw [hset, ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      have hdiff : ∀ x ∈ Set.uIcc (-2 : ℝ) 2, DifferentiableAt ℝ (fun t => ψBump t * φ (t, y)) x := by
        intro x _
        exact (((ψBump.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt).mul
          (hasDerivAt_fst_slice hφ x y).differentiableAt
      have hint_d : IntervalIntegrable (deriv (fun t => ψBump t * φ (t, y))) volume (-2) 2 := by
        have hcont_d : Continuous (deriv (fun t => ψBump t * φ (t, y))) := by
          have hc : ContDiff ℝ 1 (fun t => ψBump t * φ (t, y)) :=
            (ψBump.contDiff (n := 1)).mul ((hφ.of_le (by simp)).comp
              (contDiff_id.prodMk contDiff_const))
          exact hc.continuous_deriv le_rfl
        exact hcont_d.intervalIntegrable (-2) 2
      rw [intervalIntegral.integral_deriv_eq_sub hdiff hint_d]
      have hφ2 : φ (2, y) = 0 :=
        zero_of_not_mem_tsupport (fun h => by
          have hd : (2 : ℝ) ^ 2 + y ^ 2 < 1 := (htsupp h).1
          nlinarith)
      have hφm2 : φ (-2, y) = 0 :=
        zero_of_not_mem_tsupport (fun h => by
          have hd : (-2 : ℝ) ^ 2 + y ^ 2 < 1 := (htsupp h).1
          nlinarith)
      simp [hφ2, hφm2]
    linarith
  · simp [uVal, uDx, hy]

private lemma weak_y_u : WeakPartial slitDisk (0, 1) uVal (fun _ => 0) := by
  intro φ hφ hsupp htsupp
  have hdy_cont : Continuous (directionalDerivative (0, 1) φ) :=
    continuous_directionalDerivative hφ (0, 1)
  have hdy_supp : HasCompactSupport (directionalDerivative (0, 1) φ) :=
    hasCompactSupport_directionalDerivative hsupp
  have hL_eq : (∫ p in slitDisk, uVal p * directionalDerivative (0, 1) φ p) =
      ∫ p, uVal p * directionalDerivative (0, 1) φ p :=
    setIntegral_eq_integral_of_tsupport_subset measurableSet_slitDisk (fun p hp => by
      rw [directionalDerivative_zero_of_not_mem_tsupport (fun h => hp (htsupp h)), mul_zero])
  rw [hL_eq]
  simp only [zero_mul, integral_zero, neg_zero]
  have hintL : Integrable (fun p => uVal p * directionalDerivative (0, 1) φ p) volume :=
    integrable_uVal_mul_of_compact hdy_cont hdy_supp
  rw [Measure.volume_eq_prod ℝ ℝ] at hintL ⊢
  rw [integral_prod _ hintL]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun x => ?_))
  by_cases hx : x ≤ 0
  · have hψ0 : ψBump x = 0 := ψBump_zero_of_le_zero hx
    simp [uVal, hψ0]
  · push Not at hx
    have hzero_out : ∀ y : ℝ, y ∉ Set.Ioc (0 : ℝ) 2 →
        uVal (x, y) * directionalDerivative (0, 1) φ (x, y) = 0 := by
      intro y hy
      by_cases hy0 : y ≤ 0
      · simp [uVal, not_lt.mpr hy0]
      · push Not at hy0
        have hy2 : 2 < y := by
          by_contra hle
          exact hy ⟨hy0, not_lt.mp hle⟩
        have hnd : (x, y) ∉ disk := by
          change ¬ (x ^ 2 + y ^ 2 < 1)
          nlinarith
        rw [directionalDerivative_zero_of_not_mem_tsupport (fun h => hnd (htsupp h).1), mul_zero]
    have hset : (∫ y : ℝ, uVal (x, y) * directionalDerivative (0, 1) φ (x, y)) =
        ∫ y in Set.Ioc (0 : ℝ) 2, uVal (x, y) * directionalDerivative (0, 1) φ (x, y) :=
      (setIntegral_eq_integral_of_tsupport_subset measurableSet_Ioc hzero_out).symm
    dsimp only
    rw [hset]
    have hcongr : (∫ y in Set.Ioc (0 : ℝ) 2, uVal (x, y) * directionalDerivative (0, 1) φ (x, y)) =
        ∫ y in Set.Ioc (0 : ℝ) 2, ψBump x * deriv (fun t => φ (x, t)) y := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      simp only [uVal, hy.1, ↓reduceIte]
      rw [(hasDerivAt_snd_slice hφ x y).deriv]
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff : ∀ y ∈ Set.uIcc (0 : ℝ) 2, DifferentiableAt ℝ (fun t => φ (x, t)) y :=
      fun y _ => (hasDerivAt_snd_slice hφ x y).differentiableAt
    have hint_d : IntervalIntegrable (deriv (fun t => φ (x, t))) volume 0 2 := by
      have hcont_d : Continuous (deriv (fun t => φ (x, t))) := by
        have hc : ContDiff ℝ 1 (fun t => φ (x, t)) :=
          (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
        exact hc.continuous_deriv le_rfl
      exact hcont_d.intervalIntegrable 0 2
    rw [intervalIntegral.integral_deriv_eq_sub hdiff hint_d]
    have hφ0 : φ (x, 0) = 0 :=
      zero_of_not_mem_tsupport (fun h => (htsupp h).2 ⟨hx.le, rfl⟩)
    have hφ2 : φ (x, 2) = 0 :=
      zero_of_not_mem_tsupport (fun h => by
        have hd : x ^ 2 + (2 : ℝ) ^ 2 < 1 := (htsupp h).1
        nlinarith)
    simp [hφ0, hφ2]

private noncomputable def uSobolev : Sobolev slitDisk where
  value := uVal
  dx := uDx
  dy := fun _ => 0
  value_integrable := uVal_integrableOn
  dx_integrable := uDx_integrableOn
  dy_integrable := integrableOn_zero
  weak_x := weak_x_u
  weak_y := weak_y_u

private noncomputable def testPhi (k : ℕ) (p : Plane) : ℝ :=
  ψBump p.1 * χBump k p.2

private lemma contDiff_testPhi (k : ℕ) : ContDiff ℝ ∞ (testPhi k) := by
  unfold testPhi
  exact (ψBump.contDiff.comp contDiff_fst).mul ((χBump k).contDiff.comp contDiff_snd)

private lemma tsupport_testPhi_subset_disk (k : ℕ) : tsupport (testPhi k) ⊆ disk := by
  have hclosed : IsClosed (Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ Metric.closedBall (0 : ℝ) (1 / 4)) :=
    Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  have hsub : tsupport (testPhi k) ⊆
      Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ Metric.closedBall (0 : ℝ) (1 / 4) := by
    refine closure_minimal (fun p hp => ?_) hclosed
    rw [Function.mem_support] at hp
    unfold testPhi at hp
    have h1 : p.1 ∈ tsupport (fun x => ψBump x) :=
      subset_tsupport _ (fun h => hp (by simp [h]))
    have h2 : p.2 ∈ tsupport (fun y => χBump k y) :=
      subset_tsupport _ (fun h => hp (by simp [h]))
    rw [ψBump.tsupport_eq] at h1
    rw [(χBump k).tsupport_eq] at h2
    refine ⟨h1, ?_⟩
    rw [Metric.mem_closedBall] at h2 ⊢
    have hle : (χBump k).rOut ≤ 1 / 4 := by
      change 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / 4
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact h2.trans hle
  refine hsub.trans (fun p hp => ?_)
  rcases hp with ⟨h1, h2⟩
  rw [Metric.mem_closedBall, Real.dist_eq] at h1 h2
  have ha1 := abs_le.mp h1
  have ha2 := abs_le.mp h2
  change p.1 ^ 2 + p.2 ^ 2 < 1
  nlinarith

private lemma hasCompactSupport_testPhi (k : ℕ) : HasCompactSupport (testPhi k) := by
  have hcomp : IsCompact (Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ Metric.closedBall (0 : ℝ) (1 / 4)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine HasCompactSupport.of_support_subset_isCompact hcomp (fun p hp => ?_)
  rw [Function.mem_support] at hp
  unfold testPhi at hp
  have h1 : p.1 ∈ tsupport (fun x => ψBump x) :=
    subset_tsupport _ (fun h => hp (by simp [h]))
  have h2 : p.2 ∈ tsupport (fun y => χBump k y) :=
    subset_tsupport _ (fun h => hp (by simp [h]))
  rw [ψBump.tsupport_eq] at h1
  rw [(χBump k).tsupport_eq] at h2
  refine ⟨h1, ?_⟩
  rw [Metric.mem_closedBall] at h2 ⊢
  have hle : (χBump k).rOut ≤ 1 / 4 := by
    change 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / 4
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  exact h2.trans hle

private lemma directionalDerivative_testPhi_y (k : ℕ) (p : Plane) :
    directionalDerivative (0, 1) (testPhi k) p = ψBump p.1 * deriv (fun y => χBump k y) p.2 := by
  have h1 := hasDerivAt_snd_slice (contDiff_testPhi k) p.1 p.2
  have hχ : HasDerivAt (fun y => χBump k y) (deriv (fun y => χBump k y) p.2) p.2 :=
    (((χBump k).contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun y => testPhi k (p.1, y)) (ψBump p.1 * deriv (fun y => χBump k y) p.2) p.2 :=
    hχ.const_mul (ψBump p.1)
  exact h1.unique h2

private lemma integral_uVal_mul_dy_testPhi (k : ℕ) :
    ∫ p, uVal p * directionalDerivative (0, 1) (testPhi k) p = - ∫ x : ℝ, (ψBump x) ^ 2 := by
  have hdy_cont : Continuous (directionalDerivative (0, 1) (testPhi k)) :=
    continuous_directionalDerivative (contDiff_testPhi k) (0, 1)
  have hdy_supp : HasCompactSupport (directionalDerivative (0, 1) (testPhi k)) :=
    hasCompactSupport_directionalDerivative (hasCompactSupport_testPhi k)
  have hint : Integrable (fun p => uVal p * directionalDerivative (0, 1) (testPhi k) p) volume :=
    integrable_uVal_mul_of_compact hdy_cont hdy_supp
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [integral_prod _ hint, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have hzero_out : ∀ y : ℝ, y ∉ Set.Ioc (0 : ℝ) 2 →
      uVal (x, y) * directionalDerivative (0, 1) (testPhi k) (x, y) = 0 := by
    intro y hy
    by_cases hy0 : y ≤ 0
    · simp [uVal, not_lt.mpr hy0]
    · push Not at hy0
      have hy2 : 2 < y := by
        by_contra hle
        exact hy ⟨hy0, not_lt.mp hle⟩
      have hnd : (x, y) ∉ disk := by
        change ¬ (x ^ 2 + y ^ 2 < 1)
        nlinarith
      rw [directionalDerivative_zero_of_not_mem_tsupport
        (fun h => hnd (tsupport_testPhi_subset_disk k h)), mul_zero]
  have hset : (∫ y : ℝ, uVal (x, y) * directionalDerivative (0, 1) (testPhi k) (x, y)) =
      ∫ y in Set.Ioc (0 : ℝ) 2, uVal (x, y) * directionalDerivative (0, 1) (testPhi k) (x, y) :=
    (setIntegral_eq_integral_of_tsupport_subset measurableSet_Ioc hzero_out).symm
  dsimp only
  rw [hset]
  have hcongr : (∫ y in Set.Ioc (0 : ℝ) 2,
      uVal (x, y) * directionalDerivative (0, 1) (testPhi k) (x, y)) =
      ∫ y in Set.Ioc (0 : ℝ) 2, (ψBump x) ^ 2 * deriv (fun t => χBump k t) y := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    rw [directionalDerivative_testPhi_y k (x, y)]
    simp only [uVal, hy.1, ↓reduceIte]
    ring
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiff : ∀ y ∈ Set.uIcc (0 : ℝ) 2, DifferentiableAt ℝ (fun t => χBump k t) y :=
    fun y _ => (((χBump k).contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
  have hint_d : IntervalIntegrable (deriv (fun t => χBump k t)) volume 0 2 :=
    (((χBump k).contDiff (n := 1)).continuous_deriv le_rfl).intervalIntegrable 0 2
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hint_d]
  have hχ0 : χBump k 0 = 1 :=
    (χBump k).one_of_mem_closedBall (Metric.mem_closedBall_self (χBump k).rIn_pos.le)
  have hχ2 : χBump k 2 = 0 := by
    apply (χBump k).zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change 1 / (4 * ((k : ℝ) + 1)) ≤ 2
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  rw [hχ2, hχ0]
  ring

private lemma integral_ψBump_sq_pos : 0 < ∫ x : ℝ, (ψBump x) ^ 2 := by
  have hint : Integrable (fun x : ℝ => (ψBump x) ^ 2) volume :=
    (ψBump.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ψBump.hasCompactSupport (fun x hx => by
        rw [Function.mem_support] at hx
        exact subset_tsupport _ (fun h => hx (by simp [h]))))
  have hle : (∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), (1 : ℝ)) ≤ ∫ x : ℝ, (ψBump x) ^ 2 := by
    calc (∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), (1 : ℝ))
        = ∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), (ψBump x) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
          have hmem : x ∈ Metric.closedBall (1 / 2 : ℝ) ψBump.rIn := by
            rw [Metric.mem_closedBall, Real.dist_eq]
            change |x - 1 / 2| ≤ 1 / 8
            exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [ψBump.one_of_mem_closedBall hmem]
          norm_num
      _ ≤ ∫ x in (univ : Set ℝ), (ψBump x) ^ 2 :=
          setIntegral_mono_set hint.integrableOn
            (Filter.Eventually.of_forall (fun x => sq_nonneg _))
            (Filter.Eventually.of_forall (fun _ _ => trivial))
      _ = ∫ x : ℝ, (ψBump x) ^ 2 := by rw [Measure.restrict_univ]
  have hval : (∫ x in Set.Icc (3 / 8 : ℝ) (5 / 8), (1 : ℝ)) = 1 / 4 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

end OMA_mo_435305_Proof

open OMA_mo_435305_Proof

theorem OMA.solution : type_of% @OMA.S_mo_435305.main := by
  rintro ⟨E, c, -, hE⟩
  let v : Sobolev univ := E uSobolev
  have hval_ae : v.value =ᵐ[volume.restrict slitDisk] uVal := (hE uSobolev).1
  have hval_disk : v.value =ᵐ[volume.restrict disk] uVal := by
    rwa [Measure.restrict_congr_set disk_ae_eq_slitDisk] at hval_ae
  have hconst : ∀ k : ℕ, ∫ p, v.dy p * testPhi k p = ∫ x : ℝ, (ψBump x) ^ 2 := by
    intro k
    have hwk := v.weak_y (testPhi k) (contDiff_testPhi k) (hasCompactSupport_testPhi k)
      (Set.subset_univ _)
    simp only [Measure.restrict_univ] at hwk
    have hL1 : (∫ p, v.value p * directionalDerivative (0, 1) (testPhi k) p) =
        ∫ p in disk, v.value p * directionalDerivative (0, 1) (testPhi k) p :=
      (setIntegral_eq_integral_of_tsupport_subset measurableSet_disk (fun p hp => by
        rw [directionalDerivative_zero_of_not_mem_tsupport
          (fun h => hp (tsupport_testPhi_subset_disk k h)), mul_zero])).symm
    have hL2 : (∫ p in disk, v.value p * directionalDerivative (0, 1) (testPhi k) p) =
        ∫ p in disk, uVal p * directionalDerivative (0, 1) (testPhi k) p := by
      refine integral_congr_ae (hval_disk.mono (fun p hp => by dsimp only; rw [hp]))
    have hL3 : (∫ p in disk, uVal p * directionalDerivative (0, 1) (testPhi k) p) =
        ∫ p, uVal p * directionalDerivative (0, 1) (testPhi k) p :=
      setIntegral_eq_integral_of_tsupport_subset measurableSet_disk (fun p hp => by
        rw [directionalDerivative_zero_of_not_mem_tsupport
          (fun h => hp (tsupport_testPhi_subset_disk k h)), mul_zero])
    rw [hL1, hL2, hL3, integral_uVal_mul_dy_testPhi k] at hwk
    linarith
  have hdy_int : Integrable v.dy volume := by
    have := v.dy_integrable
    rwa [IntegrableOn, Measure.restrict_univ] at this
  have htend : Tendsto (fun k => ∫ p, v.dy p * testPhi k p) atTop (𝓝 (∫ _ : Plane, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖v.dy p‖) ?_ hdy_int.norm ?_ ?_
    · intro k
      exact hdy_int.aestronglyMeasurable.mul (contDiff_testPhi k).continuous.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall (fun p => ?_)
      rw [norm_mul]
      have hφ1 : ‖testPhi k p‖ ≤ 1 := by
        unfold testPhi
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ψBump.nonneg (χBump k).nonneg)]
        calc ψBump p.1 * χBump k p.2 ≤ 1 * 1 :=
              mul_le_mul ψBump.le_one (χBump k).le_one (χBump k).nonneg zero_le_one
          _ = 1 := one_mul 1
      calc ‖v.dy p‖ * ‖testPhi k p‖ ≤ ‖v.dy p‖ * 1 :=
            mul_le_mul_of_nonneg_left hφ1 (norm_nonneg _)
        _ = ‖v.dy p‖ := mul_one _
    · have hae : ∀ᵐ p : Plane ∂volume, p.2 ≠ 0 := by
        rw [ae_iff]
        convert volume_horiz_zero using 2
        ext p; simp
      refine hae.mono (fun p hp => ?_)
      have hpos : 0 < |p.2| := abs_pos.mpr hp
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * |p.2|))
      refine tendsto_atTop_of_eventually_const (i₀ := N) (fun k hk => ?_)
      have hχ0 : χBump k p.2 = 0 := by
        apply (χBump k).zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        change 1 / (4 * ((k : ℝ) + 1)) ≤ |p.2|
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hlt : 1 / (4 * |p.2|) < (k : ℝ) + 1 := by linarith
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < ((k : ℝ) + 1) * (4 * |p.2|) := (div_lt_iff₀ (by positivity)).mp hlt
        linarith
      simp [testPhi, hχ0]
  simp only [integral_zero] at htend
  have hlim : (∫ x : ℝ, (ψBump x) ^ 2) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hconst k).symm)) htend
  linarith [integral_ψBump_sq_pos]
