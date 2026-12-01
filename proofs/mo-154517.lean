import OMAStatements.S_mo_154517

open OMA.S_mo_154517
open MeasureTheory Filter Set

namespace OMA.S_mo_154517_Proof

/-! ### Section 1: SurvivalLaw integral identities, concavity, and Poisson laws -/

private lemma mean_pos (G : SurvivalLaw) : 0 < mean G := by
  have hcont : ContinuousWithinAt G.surv (Ici 0) 0 := G.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  set a := δ / 2 with ha_def
  have ha : 0 < a := by positivity
  have hhalf : ∀ s ∈ Ioc (0 : ℝ) a, (1 / 2 : ℝ) ≤ G.surv s := by
    intro s hs
    have hmem : s ∈ Ici (0 : ℝ) := hs.1.le
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, ha_def]
    have hclose := hball hmem hdist
    rw [Real.dist_eq, G.surv_zero] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hint_ioc : IntegrableOn G.surv (Ioc (0 : ℝ) a) :=
    G.integrableOn.mono_set Ioc_subset_Ioi_self
  have hint_const : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Ioc (0 : ℝ) a) :=
    integrableOn_const (by simp)
  have h1 : (∫ _ in Ioc (0 : ℝ) a, (1 / 2 : ℝ)) ≤ ∫ s in Ioc (0 : ℝ) a, G.surv s :=
    setIntegral_mono_on hint_const hint_ioc measurableSet_Ioc hhalf
  have h2 : (∫ s in Ioc (0 : ℝ) a, G.surv s) ≤ ∫ s in Ioi (0 : ℝ), G.surv s := by
    refine setIntegral_mono_set G.integrableOn ?_ (Eventually.of_forall fun _ hx => hx.1)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => G.nonneg s hs.le)
  have hconst : (∫ _ in Ioc (0 : ℝ) a, (1 / 2 : ℝ)) = a * (1 / 2 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  unfold mean
  linarith [mul_pos ha (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma surv_intervalIntegrable (G : SurvivalLaw) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable G.surv volume a b := by
  have hsub : uIcc a b ⊆ Ici 0 := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans ha h1
    · exact le_trans hb h1
  exact (G.continuousOn.mono hsub).intervalIntegrable

private lemma mean_eq_interval_add_tail (G : SurvivalLaw) {t : ℝ} (ht : 0 ≤ t) :
    mean G = (∫ s in (0 : ℝ)..t, G.surv s) + tailIntegral G t := by
  unfold mean tailIntegral
  have hunion : Ioc (0 : ℝ) t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) :=
    Set.disjoint_left.mpr fun s h1 h2 => not_lt.mpr h1.2 h2
  rw [← hunion,
    setIntegral_union hdisj measurableSet_Ioi
      (G.integrableOn.mono_set Ioc_subset_Ioi_self)
      (G.integrableOn.mono_set (Ioi_subset_Ioi ht)),
    intervalIntegral.integral_of_le ht]

private lemma tailIntegral_nonneg (G : SurvivalLaw) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tailIntegral G t := by
  unfold tailIntegral
  exact setIntegral_nonneg measurableSet_Ioi fun s hs => G.nonneg s (le_trans ht hs.le)

private lemma transientMean_nonneg (G : SurvivalLaw) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    0 ≤ transientMean lam G t := by
  unfold transientMean
  refine mul_nonneg hlam.le ?_
  exact intervalIntegral.integral_nonneg ht fun s hs => G.nonneg s hs.1

private lemma transientMean_mono (G : SurvivalLaw) {lam s t : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    transientMean lam G s ≤ transientMean lam G t := by
  unfold transientMean
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (surv_intervalIntegrable G le_rfl hs) (surv_intervalIntegrable G hs (le_trans hs hst))
  have hnn : 0 ≤ ∫ u in s..t, G.surv u :=
    intervalIntegral.integral_nonneg hst fun u hu => G.nonneg u (le_trans hs hu.1)
  linarith

private lemma transientMean_concave (G : SurvivalLaw) {lam : ℝ} (hlam : 0 < lam) :
    ConcaveOn ℝ (Ici 0) (transientMean lam G) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hpair : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → ∀ ⦃c d : ℝ⦄, 0 ≤ c → 0 ≤ d → c + d = 1 →
      c * transientMean lam G u + d * transientMean lam G v ≤
        transientMean lam G (c * u + d * v) := by
    intro u v hu huv c d hc hd hcd
    set z := c * u + d * v
    have huz : u ≤ z := by nlinarith
    have hzv : z ≤ v := by nlinarith
    have hz : 0 ≤ z := le_trans hu huz
    have hv : 0 ≤ v := le_trans hu huv
    have h1 : (∫ s in u..z, G.surv z) ≤ ∫ s in u..z, G.surv s :=
      intervalIntegral.integral_mono_on huz intervalIntegrable_const
        (surv_intervalIntegrable G hu hz) fun s hs => G.antitone (le_trans hu hs.1) hs.2
    have h2 : (∫ s in z..v, G.surv s) ≤ ∫ s in z..v, G.surv z :=
      intervalIntegral.integral_mono_on hzv (surv_intervalIntegrable G hz hv)
        intervalIntegrable_const fun s hs => G.antitone hz hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (surv_intervalIntegrable G le_rfl hu) (surv_intervalIntegrable G hu hz)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (surv_intervalIntegrable G le_rfl hz) (surv_intervalIntegrable G hz hv)
    have hzu : z - u = d * (v - u) := by
      have : u = (c + d) * u := by rw [hcd, one_mul]
      linarith
    have hvz : v - z = c * (v - u) := by
      have : v = (c + d) * v := by rw [hcd, one_mul]
      linarith
    have hmul : d * (∫ s in z..v, G.surv s) ≤ c * (∫ s in u..z, G.surv s) := by
      calc
        d * (∫ s in z..v, G.surv s) ≤ d * ((v - z) * G.surv z) :=
          mul_le_mul_of_nonneg_left h2 hd
        _ = c * ((z - u) * G.surv z) := by rw [hzu, hvz]; ring
        _ ≤ c * (∫ s in u..z, G.surv s) := mul_le_mul_of_nonneg_left h1 hc
    unfold transientMean
    have hcomb :
        c * (∫ s in (0 : ℝ)..u, G.surv s) + d * (∫ s in (0 : ℝ)..v, G.surv s) ≤
          ∫ s in (0 : ℝ)..z, G.surv s := by
      have : (c + d) * (∫ s in (0 : ℝ)..z, G.surv s) = ∫ s in (0 : ℝ)..z, G.surv s := by
        rw [hcd, one_mul]
      nlinarith
    nlinarith
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hpair hx hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * transientMean lam G x)]
    exact hpair hy hyx hb ha (by linarith)

private lemma hasDerivAt_transientMean (G : SurvivalLaw) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (transientMean lam G) (lam * G.surv t) t := by
  have hint : IntervalIntegrable G.surv volume 0 t := surv_intervalIntegrable G le_rfl ht.le
  have hcont : ContinuousAt G.surv t := G.continuousOn.continuousAt (Ici_mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter G.surv (nhds t) volume :=
    (G.continuousOn.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  exact hd.const_mul lam

private lemma tendsto_transientMean (G : SurvivalLaw) (lam : ℝ) :
    Tendsto (transientMean lam G) atTop (nhds (lam * mean G)) := by
  unfold transientMean mean
  have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) G.integrableOn tendsto_id
  simpa using ht.const_mul lam

private lemma tendsto_tailIntegral (G : SurvivalLaw) :
    Tendsto (tailIntegral G) atTop (nhds 0) := by
  have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) G.integrableOn tendsto_id
  have hsub : Tendsto (fun t : ℝ => mean G - ∫ s in (0 : ℝ)..t, G.surv s) atTop (nhds 0) := by
    have := ht.const_sub (mean G)
    simpa [mean] using this
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  linarith [mean_eq_interval_add_tail G ht0]

private lemma poissonPMF_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ poissonPMF r k := by
  unfold poissonPMF
  positivity

private lemma poissonPMF_hasSum (r : ℝ) : HasSum (poissonPMF r) 1 := by
  have hexp : HasSum (fun k : ℕ => r ^ k / (Nat.factorial k : ℝ)) (Real.exp r) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp r
  have hmul := hexp.mul_left (Real.exp (-r))
  have heq : (fun k : ℕ => Real.exp (-r) * (r ^ k / (Nat.factorial k : ℝ))) = poissonPMF r := by
    funext k; unfold poissonPMF; ring
  rw [heq, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  exact hmul

private lemma poissonPMF_conv (r₁ r₂ : ℝ) (k : ℕ) :
    pmfConv (poissonPMF r₁) (poissonPMF r₂) k = poissonPMF (r₁ + r₂) k := by
  unfold pmfConv poissonPMF
  have hbinom := add_pow r₁ r₂ k
  have hterm :
      ∀ j ∈ Finset.range (k + 1),
        (Real.exp (-r₁) * r₁ ^ j / (Nat.factorial j : ℝ)) *
            (Real.exp (-r₂) * r₂ ^ (k - j) / (Nat.factorial (k - j) : ℝ)) =
          Real.exp (-(r₁ + r₂)) / (Nat.factorial k : ℝ) *
            (r₁ ^ j * r₂ ^ (k - j) * (Nat.choose k j : ℝ)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (Nat.choose k j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (k - j) : ℝ) =
        (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hf1 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hf2 : (Nat.factorial (k - j) : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    rw [neg_add, Real.exp_add]
    field_simp [hf1, hf2, hfk]
    rw [← hch]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hbinom]
  ring

private lemma poissonPMF_thinning (Λ p : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => poissonPMF Λ n * binomPMF n p k) (poissonPMF (Λ * p) k) := by
  rw [← hasSum_nat_add_iff' k]
  have hinit : ∑ i ∈ Finset.range k, poissonPMF Λ i * binomPMF i p k = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    simp [binomPMF, Nat.choose_eq_zero_of_lt hik]
  rw [hinit, sub_zero]
  have hbase : HasSum (fun n : ℕ => (Λ * (1 - p)) ^ n / (Nat.factorial n : ℝ))
      (Real.exp (Λ * (1 - p))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Λ * (1 - p))
  have hmul := hbase.mul_left (Real.exp (-Λ) * (Λ * p) ^ k / (Nat.factorial k : ℝ))
  have hfun :
      (fun n : ℕ => (Real.exp (-Λ) * (Λ * p) ^ k / (Nat.factorial k : ℝ)) *
          ((Λ * (1 - p)) ^ n / (Nat.factorial n : ℝ))) =
        fun n : ℕ => poissonPMF Λ (n + k) * binomPMF (n + k) p k := by
    funext n
    unfold poissonPMF binomPMF
    have hch : (Nat.choose (n + k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (n + k) : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hfnk : (Nat.factorial (n + k) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_add, mul_pow, mul_pow]
    field_simp [hfk, hfn, hfnk]
    rw [← hch]
    ring
  have hval :
      Real.exp (-Λ) * (Λ * p) ^ k / (Nat.factorial k : ℝ) * Real.exp (Λ * (1 - p)) =
        poissonPMF (Λ * p) k := by
    unfold poissonPMF
    have hexp : Real.exp (-Λ) * Real.exp (Λ * (1 - p)) = Real.exp (-(Λ * p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-Λ) * (Λ * p) ^ k / (Nat.factorial k : ℝ) * Real.exp (Λ * (1 - p))
          = (Real.exp (-Λ) * Real.exp (Λ * (1 - p))) * (Λ * p) ^ k / (Nat.factorial k : ℝ) := by ring
      _ = Real.exp (-(Λ * p)) * (Λ * p) ^ k / (Nat.factorial k : ℝ) := by rw [hexp]
  rw [hfun, hval] at hmul
  exact hmul

private lemma tvDist_poisson_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    tvDist (poissonPMF r₁) (poissonPMF r₂) ≤ 1 - Real.exp (-(r₂ - r₁)) := by
  set δ := r₂ - r₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hr
  set c := Real.exp (-δ)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdom_k : ∀ k : ℕ, c * poissonPMF r₁ k ≤ poissonPMF r₂ k := by
    intro k
    have hconv : poissonPMF r₂ k = pmfConv (poissonPMF r₁) (poissonPMF δ) k := by
      rw [poissonPMF_conv]; congr 1; ring
    rw [hconv]
    unfold pmfConv
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hsingle := Finset.single_le_sum
      (f := fun j => poissonPMF r₁ j * poissonPMF δ (k - j))
      (fun j _ => mul_nonneg (poissonPMF_nonneg hr₁ j) (poissonPMF_nonneg hδ (k - j))) hmem
    have hterm : poissonPMF r₁ k * poissonPMF δ (k - k) = c * poissonPMF r₁ k := by
      simp [poissonPMF, c]; ring
    linarith
  have habs_le : ∀ k : ℕ,
      |poissonPMF r₁ k - poissonPMF r₂ k| ≤
        (poissonPMF r₂ k - c * poissonPMF r₁ k) + (1 - c) * poissonPMF r₁ k := by
    intro k
    have h1 : 0 ≤ poissonPMF r₂ k - c * poissonPMF r₁ k := sub_nonneg.mpr (hdom_k k)
    have h2 : 0 ≤ (1 - c) * poissonPMF r₁ k :=
      mul_nonneg (sub_nonneg.mpr hc1) (poissonPMF_nonneg hr₁ k)
    have hsplit : poissonPMF r₁ k - poissonPMF r₂ k =
        (1 - c) * poissonPMF r₁ k - (poissonPMF r₂ k - c * poissonPMF r₁ k) := by ring
    rw [hsplit]
    calc
      |(1 - c) * poissonPMF r₁ k - (poissonPMF r₂ k - c * poissonPMF r₁ k)|
          ≤ |(1 - c) * poissonPMF r₁ k| + |poissonPMF r₂ k - c * poissonPMF r₁ k| :=
        abs_sub _ _
      _ = (1 - c) * poissonPMF r₁ k + (poissonPMF r₂ k - c * poissonPMF r₁ k) := by
        rw [abs_of_nonneg h2, abs_of_nonneg h1]
      _ = (poissonPMF r₂ k - c * poissonPMF r₁ k) + (1 - c) * poissonPMF r₁ k := by ring
  have hsum_rhs :
      HasSum (fun k : ℕ => (poissonPMF r₂ k - c * poissonPMF r₁ k) + (1 - c) * poissonPMF r₁ k)
        (2 * (1 - c)) := by
    have h1 := (poissonPMF_hasSum r₂).sub ((poissonPMF_hasSum r₁).mul_left c)
    have h2 := (poissonPMF_hasSum r₁).mul_left (1 - c)
    have h12 := h1.add h2
    have hval : 1 - c * 1 + (1 - c) * 1 = 2 * (1 - c) := by ring
    rwa [hval] at h12
  have hsum_lhs : Summable (fun k : ℕ => |poissonPMF r₁ k - poissonPMF r₂ k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) habs_le hsum_rhs.summable
  have htsum : (∑' k : ℕ, |poissonPMF r₁ k - poissonPMF r₂ k|) ≤ 2 * (1 - c) := by
    rw [← hsum_rhs.tsum_eq]
    exact hsum_lhs.tsum_le_tsum habs_le hsum_rhs.summable
  unfold tvDist
  linarith

private lemma tvDist_nonneg (p q : ℕ → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

private lemma tvDist_symm (p q : ℕ → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  refine tsum_congr fun k => abs_sub_comm (p k) (q k)

private lemma summable_poissonPMF_sub (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Summable (fun k : ℕ => |poissonPMF r₁ k - poissonPMF r₂ k|) := by
  have hsum : Summable (fun k : ℕ => poissonPMF r₁ k + poissonPMF r₂ k) :=
    (poissonPMF_hasSum r₁).summable.add (poissonPMF_hasSum r₂).summable
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum
  calc
    |poissonPMF r₁ k - poissonPMF r₂ k| ≤ |poissonPMF r₁ k| + |poissonPMF r₂ k| := abs_sub _ _
    _ = poissonPMF r₁ k + poissonPMF r₂ k := by
      rw [abs_of_nonneg (poissonPMF_nonneg hr₁ k), abs_of_nonneg (poissonPMF_nonneg hr₂ k)]

private lemma tvDist_triangle_poisson {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) :
    tvDist (poissonPMF r₁) (poissonPMF r₃) ≤
      tvDist (poissonPMF r₁) (poissonPMF r₂) + tvDist (poissonPMF r₂) (poissonPMF r₃) := by
  unfold tvDist
  have h12 := summable_poissonPMF_sub r₁ r₂ hr₁ hr₂
  have h23 := summable_poissonPMF_sub r₂ r₃ hr₂ hr₃
  have h13 := summable_poissonPMF_sub r₁ r₃ hr₁ hr₃
  have hle :
      (∑' k : ℕ, |poissonPMF r₁ k - poissonPMF r₃ k|) ≤
        (∑' k : ℕ, |poissonPMF r₁ k - poissonPMF r₂ k|) +
          (∑' k : ℕ, |poissonPMF r₂ k - poissonPMF r₃ k|) := by
    rw [← h12.tsum_add h23]
    exact h13.tsum_le_tsum (fun k => abs_sub_le _ _ _) (h12.add h23)
  linarith

private lemma part1_insensitivity : MGIInsensitivityAndTransientLaw := by
  have htv_conv : ∀ (G : SurvivalLaw) (lam : ℝ), 0 < lam →
      (∀ t : ℝ, 0 ≤ t →
          tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)) ≤
            1 - Real.exp (-(lam * tailIntegral G t)) ∧
          1 - Real.exp (-(lam * tailIntegral G t)) ≤ lam * tailIntegral G t) ∧
      Tendsto (fun t => tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)))
        atTop (nhds 0) ∧
      (∀ k : ℕ,
          Tendsto (fun t => poissonPMF (transientMean lam G t) k)
            atTop (nhds (poissonPMF (lam * mean G) k))) := by
    intro G lam hlam
    have hbound : ∀ t : ℝ, 0 ≤ t →
        tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)) ≤
          1 - Real.exp (-(lam * tailIntegral G t)) ∧
        1 - Real.exp (-(lam * tailIntegral G t)) ≤ lam * tailIntegral G t := by
      intro t ht
      have hdiff : lam * mean G - transientMean lam G t = lam * tailIntegral G t := by
        unfold transientMean
        rw [mean_eq_interval_add_tail G ht]
        ring
      have hle : transientMean lam G t ≤ lam * mean G := by
        have hnn : 0 ≤ lam * tailIntegral G t := mul_nonneg hlam.le (tailIntegral_nonneg G ht)
        linarith
      have htv := tvDist_poisson_le (transientMean_nonneg G hlam ht) hle
      rw [hdiff] at htv
      refine ⟨htv, ?_⟩
      linarith [Real.add_one_le_exp (-(lam * tailIntegral G t))]
    have htend_tv :
        Tendsto (fun t => tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)))
          atTop (nhds 0) := by
      have hupper : Tendsto (fun t => lam * tailIntegral G t) atTop (nhds 0) := by
        simpa using (tendsto_tailIntegral G).const_mul lam
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Eventually.of_forall fun t => tvDist_nonneg _ _
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hbound t ht).1.trans (hbound t ht).2
    have htend_k : ∀ k : ℕ,
        Tendsto (fun t => poissonPMF (transientMean lam G t) k)
          atTop (nhds (poissonPMF (lam * mean G) k)) := by
      intro k
      have hcont : Continuous (fun r : ℝ => poissonPMF r k) := by
        unfold poissonPMF
        fun_prop
      exact (hcont.continuousAt.tendsto).comp (tendsto_transientMean G lam)
    exact ⟨hbound, htend_tv, htend_k⟩
  refine ⟨?_, poissonPMF_hasSum, poissonPMF_conv, poissonPMF_thinning, htv_conv, ?_⟩
  · intro G lam hlam
    refine ⟨mean_pos G, fun t ht => transientMean_nonneg G hlam ht,
      fun s t hs hst => transientMean_mono G hlam hs hst,
      transientMean_concave G hlam,
      fun t ht => hasDerivAt_transientMean G lam ht,
      fun t ht => ?_,
      tendsto_transientMean G lam⟩
    unfold transientMean
    rw [mean_eq_interval_add_tail G ht]
    ring
  · intro G₁ G₂ lam hlam hmean
    refine ⟨fun k => by rw [hmean], ?_⟩
    have h1 := (htv_conv G₁ lam hlam).2.1
    have h2 := (htv_conv G₂ lam hlam).2.1
    have hsum : Tendsto (fun t =>
        tvDist (poissonPMF (transientMean lam G₁ t)) (poissonPMF (lam * mean G₁)) +
        tvDist (poissonPMF (transientMean lam G₂ t)) (poissonPMF (lam * mean G₂)))
        atTop (nhds 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => tvDist_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have htri := tvDist_triangle_poisson
      (transientMean_nonneg G₁ hlam ht)
      (mul_nonneg hlam.le (mean_pos G₁).le)
      (transientMean_nonneg G₂ hlam ht)
    rw [hmean] at htri ⊢
    rw [tvDist_symm (poissonPMF (lam * mean G₂)) (poissonPMF (transientMean lam G₂ t))] at htri
    exact htri

/-! ### Section 2: Transient Dynamics from `N` Initial Fish and Equilibrium Stationarity -/

private lemma binomPMF_eq_zero_of_lt {N k : ℕ} (p : ℝ) (h : N < k) : binomPMF N p k = 0 := by
  simp [binomPMF, Nat.choose_eq_zero_of_lt h]

private lemma sum_binomPMF (N : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (N + 1), binomPMF N p j = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF
  ring

private lemma sum_mul_binomPMF (N : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) * binomPMF N p j = (N : ℝ) * p := by
  cases N with
  | zero => simp [binomPMF]
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ i ∈ Finset.range (M + 1),
        ((i + 1 : ℕ) : ℝ) * binomPMF (M + 1) p (i + 1) =
          ((M + 1 : ℕ) : ℝ) * p * binomPMF M p i := by
      intro i _
      unfold binomPMF
      have hch : ((M + 1 : ℕ) : ℝ) * (Nat.choose M i : ℝ) =
          ((i + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (i + 1) : ℝ) := by
        have := (Nat.add_one_mul_choose_eq M i).trans (Nat.mul_comm _ _)
        exact_mod_cast this
      rw [Nat.succ_sub_succ, pow_succ]
      calc
        ((i + 1 : ℕ) : ℝ) * ((Nat.choose (M + 1) (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (M - i))
            = (((i + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (i + 1) : ℝ)) *
                (p ^ i * p * (1 - p) ^ (M - i)) := by ring
        _ = (((M + 1 : ℕ) : ℝ) * (Nat.choose M i : ℝ)) * (p ^ i * p * (1 - p) ^ (M - i)) := by
            rw [← hch]
        _ = ((M + 1 : ℕ) : ℝ) * p * ((Nat.choose M i : ℝ) * p ^ i * (1 - p) ^ (M - i)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF M p, mul_one]

private lemma poissonPMF_expect_hasSum (r : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poissonPMF r k) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hmul := (poissonPMF_hasSum r).mul_left r
  rw [mul_one] at hmul
  have hfun : (fun n : ℕ => r * poissonPMF r n) =
      fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonPMF r (n + 1) := by
    funext n
    unfold poissonPMF
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfn, hn1]
  rwa [hfun] at hmul

private lemma pmfConv_binom_eq (N : ℕ) (p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    pmfConv (binomPMF N p) g k =
      ∑ j ∈ Finset.range (N + 1), if j ≤ k then binomPMF N p j * g (k - j) else 0 := by
  unfold pmfConv
  rcases le_total k N with hkn | hnk
  · have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hkn)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_pos hjk]
    · intro j _ hjk
      have hnot : ¬ j ≤ k := fun h => hjk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      rw [if_neg hnot]
  · have hsub : Finset.range (N + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.succ_le_succ hnk)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnk
      rw [if_pos hjk]
    · intro j _ hjn
      have hlt : N < j := Nat.lt_of_not_ge fun h => hjn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      rw [binomPMF_eq_zero_of_lt p hlt, zero_mul]

private lemma hasSum_shifted_poisson (r : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => if j ≤ k then poissonPMF r (k - j) else 0) 1 := by
  rw [← hasSum_nat_add_iff' j]
  have hinit : ∑ i ∈ Finset.range j, (if j ≤ i then poissonPMF r (i - j) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
  rw [hinit, sub_zero]
  have hfun : (fun n : ℕ => if j ≤ n + j then poissonPMF r (n + j - j) else 0) = poissonPMF r := by
    funext n
    rw [if_pos (Nat.le_add_left j n), Nat.add_sub_cancel]
  rw [hfun]
  exact poissonPMF_hasSum r

private lemma hasSum_mul_shifted_poisson (r : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) * (if j ≤ k then poissonPMF r (k - j) else 0)) ((j : ℝ) + r) := by
  rw [← hasSum_nat_add_iff' j]
  have hinit : ∑ i ∈ Finset.range j,
      (i : ℝ) * (if j ≤ i then poissonPMF r (i - j) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hi)), mul_zero]
  rw [hinit, sub_zero]
  have hfun :
      (fun n : ℕ => ((n + j : ℕ) : ℝ) * (if j ≤ n + j then poissonPMF r (n + j - j) else 0)) =
        fun n : ℕ => (j : ℝ) * poissonPMF r n + (n : ℝ) * poissonPMF r n := by
    funext n
    rw [if_pos (Nat.le_add_left j n), Nat.add_sub_cancel]
    push_cast
    ring
  rw [hfun]
  have h1 := (poissonPMF_hasSum r).mul_left (j : ℝ)
  rw [mul_one] at h1
  exact h1.add (poissonPMF_expect_hasSum r)

private lemma part2_transientAndStationary : TransientDynamicsAndStationarity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N H G lam t _ _
    dsimp only
    set p := H.surv t
    set r := transientMean lam G t
    have hP_one : HasSum (pmfConv (binomPMF N p) (poissonPMF r)) 1 := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          HasSum (fun k : ℕ => if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0)
            (binomPMF N p j) := by
        intro j _
        have h := (hasSum_shifted_poisson r j).mul_left (binomPMF N p j)
        rw [mul_one] at h
        have hfun :
            (fun k : ℕ => binomPMF N p j * if j ≤ k then poissonPMF r (k - j) else 0) =
              fun k : ℕ => if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0 := by
          funext k; split_ifs <;> ring
        rwa [hfun] at h
      have hsum := hasSum_sum hterm
      rw [sum_binomPMF N p] at hsum
      have hfun : (fun k : ℕ => ∑ j ∈ Finset.range (N + 1),
            if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0) =
          pmfConv (binomPMF N p) (poissonPMF r) :=
        funext fun k => (pmfConv_binom_eq N p (poissonPMF r) k).symm
      rwa [hfun] at hsum
    have hP_exp : HasSum (fun k : ℕ => (k : ℝ) * pmfConv (binomPMF N p) (poissonPMF r) k)
        (expectedPop N H G lam t) := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          HasSum (fun k : ℕ => (k : ℝ) * (if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0))
            (binomPMF N p j * ((j : ℝ) + r)) := by
        intro j _
        have h := (hasSum_mul_shifted_poisson r j).mul_left (binomPMF N p j)
        have hfun :
            (fun k : ℕ => binomPMF N p j * ((k : ℝ) * if j ≤ k then poissonPMF r (k - j) else 0)) =
              fun k : ℕ => (k : ℝ) * (if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0) := by
          funext k; split_ifs <;> ring
        rwa [hfun] at h
      have hsum := hasSum_sum hterm
      have hval : ∑ j ∈ Finset.range (N + 1), binomPMF N p j * ((j : ℝ) + r) =
          expectedPop N H G lam t := by
        have hsplit : ∀ j ∈ Finset.range (N + 1),
            binomPMF N p j * ((j : ℝ) + r) = (j : ℝ) * binomPMF N p j + binomPMF N p j * r := by
          intro j _; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_mul_binomPMF N p, sum_binomPMF N p, one_mul]
        rfl
      have hfun :
          (fun k : ℕ => ∑ j ∈ Finset.range (N + 1),
              (k : ℝ) * (if j ≤ k then binomPMF N p j * poissonPMF r (k - j) else 0)) =
            fun k : ℕ => (k : ℝ) * pmfConv (binomPMF N p) (poissonPMF r) k := by
        funext k
        rw [pmfConv_binom_eq N p (poissonPMF r) k, Finset.mul_sum]
      rwa [hfun, hval] at hsum
    exact ⟨hP_one, hP_exp⟩
  · intro N H G lam t h' ht hH
    unfold expectedPop
    exact (hH.const_mul (N : ℝ)).add (hasDerivAt_transientMean G lam ht)
  · intro G
    have hμ : 0 < mean G := mean_pos G
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold residualSurv tailIntegral mean
      exact div_self hμ.ne'
    · intro t ht
      unfold residualSurv
      have hnn := tailIntegral_nonneg G ht
      have hle : tailIntegral G t ≤ mean G := by
        have := mean_eq_interval_add_tail G ht
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, G.surv s :=
          intervalIntegral.integral_nonneg ht fun s hs => G.nonneg s hs.1
        linarith
      exact ⟨div_nonneg hnn hμ.le, (div_le_one hμ).mpr hle⟩
    · intro s t hs hst
      unfold residualSurv
      refine div_le_div_of_nonneg_right ?_ hμ.le
      have h1 := mean_eq_interval_add_tail G hs
      have h2 := mean_eq_interval_add_tail G (le_trans hs hst)
      have hmono := transientMean_mono G (lam := 1) one_pos hs hst
      unfold transientMean at hmono
      linarith
    · intro t ht
      have htail_deriv : HasDerivAt (tailIntegral G) (-G.surv t) t := by
        have h1 : HasDerivAt (fun x => mean G - transientMean 1 G x) (-(1 * G.surv t)) t :=
          (hasDerivAt_transientMean G 1 ht).const_sub (mean G)
        have heq : (fun x => mean G - transientMean 1 G x) =ᶠ[nhds t] tailIntegral G := by
          filter_upwards [Ioi_mem_nhds ht] with x hx
          unfold transientMean
          linarith [mean_eq_interval_add_tail G hx.le]
        simpa using h1.congr_of_eventuallyEq heq.symm
      unfold residualSurv
      exact htail_deriv.div_const (mean G)
  · intro G lam t _ ht
    have hμ : mean G ≠ 0 := (mean_pos G).ne'
    have hsum : lam * mean G * residualSurv G t + transientMean lam G t = lam * mean G := by
      unfold residualSurv transientMean
      have h1 := mean_eq_interval_add_tail G ht
      field_simp [hμ]
      linarith
    refine ⟨hsum, fun k => ?_⟩
    rw [poissonPMF_conv, hsum]

/-! ### Section 3: Exact Uniqueness / Necessity of the Full Survival Function -/

private lemma part3_uniqueness : TransientUniqueness := by
  intro G₁ G₂ lam hlam
  constructor
  · intro hm t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [G₁.surv_zero, G₂.surv_zero]
    · have hd1 := hasDerivAt_transientMean G₁ lam hpos
      have hd2 := hasDerivAt_transientMean G₂ lam hpos
      have heq : transientMean lam G₁ =ᶠ[nhds t] transientMean lam G₂ := by
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        exact hm x hx.le
      have hderiv_eq : lam * G₁.surv t = lam * G₂.surv t :=
        (hd1.congr_of_eventuallyEq heq.symm).unique hd2
      exact mul_left_cancel₀ hlam.ne' hderiv_eq
  · intro hsurv t ht
    unfold transientMean
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    exact hsurv s hs.1

/-! ### Section 4 & 5 Helpers: Explicit Exponential, Erlang-2, and Mixture Survival Laws -/

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ s in Ioi c, Real.exp (-r * s)) = Real.exp (-r * c) / r := by
  have hderiv : ∀ x ∈ Ici c,
      HasDerivAt (fun s => -Real.exp (-r * s) / r) (Real.exp (-r * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ => -r * s) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-r * s)) (Real.exp (-r * x) * (-r)) x :=
      hlin.exp
    refine (hexp.neg.div_const r).congr_deriv ?_
    field_simp [hr.ne']
  have htend : Tendsto (fun s : ℝ => -Real.exp (-r * s) / r) atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => -r * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    have h2 : Tendsto (fun s : ℝ => Real.exp (-r * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg.div_const r)
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-r * s)) (Ioi c) :=
    integrableOn_exp_mul_Ioi (by linarith) c
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa only [zero_sub, neg_div, neg_neg] using hval

private lemma intervalIntegral_exp_neg_mul {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-r * s)) = (1 - Real.exp (-r * t)) / r := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -Real.exp (-r * s) / r) (Real.exp (-r * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ => -r * s) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    refine (hlin.exp.neg.div_const r).congr_deriv ?_
    field_simp [hr.ne']
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-r * s)) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private noncomputable def expLaw (r : ℝ) (hr : 0 < r) : SurvivalLaw where
  surv := fun t => Real.exp (-r * t)
  surv_zero := by simp
  nonneg := fun t _ => (Real.exp_pos _).le
  le_one := fun t ht => Real.exp_le_one_iff.mpr (by nlinarith)
  antitone := fun s t _ hst => Real.exp_le_exp.mpr (by nlinarith)
  continuousOn := (by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t)).continuousOn
  integrableOn := integrableOn_exp_mul_Ioi (by linarith) 0

private noncomputable def erlangTwoLaw : SurvivalLaw where
  surv := fun t => (1 + 2 * t) * Real.exp (-2 * t)
  surv_zero := by simp
  nonneg := fun t ht => mul_nonneg (by linarith) (Real.exp_pos _).le
  le_one := fun t ht => by
    have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have h2 : (1 + 2 * t) * Real.exp (-2 * t) ≤ Real.exp (2 * t) * Real.exp (-2 * t) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero] at h2
    exact h2
  antitone := fun s t hs hst => by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun u => (1 + 2 * u) * Real.exp (-2 * u))
        (-4 * x * Real.exp (-2 * x)) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * x) * (-2)) x :=
        (by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ) : HasDerivAt (fun u : ℝ => -2 * u) (-2) x).exp
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hanti : AntitoneOn (fun u => (1 + 2 * u) * Real.exp (-2 * u)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (by fun_prop : Continuous fun u : ℝ => (1 + 2 * u) * Real.exp (-2 * u)).continuousOn
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [(hderiv x).deriv]
          have hpos : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
          nlinarith [hx.out])
    exact hanti hs (le_trans hs hst) hst
  continuousOn :=
    (by fun_prop : Continuous fun t : ℝ => (1 + 2 * t) * Real.exp (-2 * t)).continuousOn
  integrableOn := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * Real.exp (-1 * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
    refine hdom.mono'
      ((by fun_prop : Continuous fun t : ℝ => (1 + 2 * t) * Real.exp (-2 * t)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    have h1 : 1 + 2 * t ≤ 2 * Real.exp t := by linarith [Real.add_one_le_exp t]
    calc
      (1 + 2 * t) * Real.exp (-2 * t) ≤ (2 * Real.exp t) * Real.exp (-2 * t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * Real.exp (-1 * t) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

private lemma erlangTwoLaw_mean : mean erlangTwoLaw = 1 := by
  unfold mean erlangTwoLaw
  dsimp only
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => -(1 + s) * Real.exp (-2 * s)) ((1 + 2 * x) * Real.exp (-2 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(1 + s)) (-1) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * x) * (-2)) x :=
      (by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ) : HasDerivAt (fun u : ℝ => -2 * u) (-2) x).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have htend : Tendsto (fun s : ℝ => -(1 + s) * Real.exp (-2 * s)) atTop (nhds 0) := by
    have hneg_exp : Tendsto (fun s : ℝ => -Real.exp (-s)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_exp tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have h1 : (1 + s) * Real.exp (-2 * s) ≤ Real.exp s * Real.exp (-2 * s) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp s]) (Real.exp_pos _).le
      rw [← Real.exp_add] at h1
      have h2 : s + -2 * s = -s := by ring
      rw [h2] at h1
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have : 0 ≤ (1 + s) * Real.exp (-2 * s) := mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv erlangTwoLaw.integrableOn htend
  simp only [add_zero, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at hval
  exact hval

private lemma erlangTwoLaw_intervalIntegral (t : ℝ) :
    (∫ s in (0 : ℝ)..t, erlangTwoLaw.surv s) = 1 - (1 + t) * Real.exp (-2 * t) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -(1 + s) * Real.exp (-2 * s)) (erlangTwoLaw.surv x) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(1 + s)) (-1) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * x) * (-2)) x :=
      (by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ) : HasDerivAt (fun u : ℝ => -2 * u) (-2) x).exp
    refine (h1.mul h2).congr_deriv ?_
    unfold erlangTwoLaw; dsimp only; ring
  have hint : IntervalIntegrable erlangTwoLaw.surv volume 0 t :=
    (by unfold erlangTwoLaw; fun_prop : Continuous erlangTwoLaw.surv).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero, mul_zero, Real.exp_zero, mul_one]
  ring

private noncomputable def convexMixLaw (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (G₁ G₂ : SurvivalLaw) : SurvivalLaw where
  surv := fun t => θ * G₁.surv t + (1 - θ) * G₂.surv t
  surv_zero := by rw [G₁.surv_zero, G₂.surv_zero]; ring
  nonneg := fun t ht => add_nonneg (mul_nonneg hθ0 (G₁.nonneg t ht))
    (mul_nonneg (sub_nonneg.mpr hθ1) (G₂.nonneg t ht))
  le_one := fun t ht => by
    have h1 := G₁.le_one t ht
    have h2 := G₂.le_one t ht
    nlinarith
  antitone := fun s t hs hst => by
    have h1 := G₁.antitone hs hst
    have h2 := G₂.antitone hs hst
    nlinarith
  continuousOn := (G₁.continuousOn.const_mul θ).add (G₂.continuousOn.const_mul (1 - θ))
  integrableOn := (G₁.integrableOn.const_mul θ).add (G₂.integrableOn.const_mul (1 - θ))

private lemma convexMixLaw_mean (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (G₁ G₂ : SurvivalLaw) :
    mean (convexMixLaw θ hθ0 hθ1 G₁ G₂) = θ * mean G₁ + (1 - θ) * mean G₂ := by
  unfold mean convexMixLaw
  dsimp only
  rw [integral_add (G₁.integrableOn.const_mul θ) (G₂.integrableOn.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul]

private lemma part4_counterexamples : BimodalInfantMortalityCounterexamples := by
  set G₁ := expLaw 1 one_pos
  set G_fast := expLaw 6 (by norm_num)
  set G_slow := expLaw (1 / 2) (by norm_num)
  set G_bimod := convexMixLaw (6 / 11 : ℝ) (by norm_num) (by norm_num) G_fast G_slow
  set G₃ := erlangTwoLaw
  have hmean_exp : ∀ {r : ℝ} (hr : 0 < r), mean (expLaw r hr) = 1 / r := by
    intro r hr
    unfold mean expLaw
    dsimp only
    rw [integral_exp_neg_mul_Ioi hr 0]
    simp
  have hmean1 : mean G₁ = 1 := by
    rw [hmean_exp one_pos]; norm_num
  have hmean_bimod : mean G_bimod = 1 := by
    rw [convexMixLaw_mean, hmean_exp, hmean_exp]
    norm_num
  have hmean3 : mean G₃ = 1 := erlangTwoLaw_mean
  have hmed1 : G₁.surv (Real.log 2) = 1 / 2 := by
    unfold G₁ expLaw
    dsimp only
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hval3 : G₃.surv (Real.log 2) = (1 + 2 * Real.log 2) / 4 := by
    unfold G₃ erlangTwoLaw
    dsimp only
    have hexp : Real.exp (-2 * Real.log 2) = 1 / 4 := by
      have : -2 * Real.log 2 = -(Real.log 2 + Real.log 2) := by ring
      rw [this, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
      norm_num
    rw [hexp]; ring
  have hval_bimod :
      G_bimod.surv (Real.log 2) = 6 / (11 * 64) + (5 / 11) * (Real.sqrt 2)⁻¹ := by
    unfold G_bimod convexMixLaw G_fast G_slow expLaw
    dsimp only
    have h1 : Real.exp (-6 * Real.log 2) = 1 / 64 := by
      have : -6 * Real.log 2 = -((6 : ℕ) * Real.log 2) := by push_cast; ring
      rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have h2 : Real.exp (-(1 / 2 : ℝ) * Real.log 2) = (Real.sqrt 2)⁻¹ := by
      have hsq : Real.exp ((1 / 2 : ℝ) * Real.log 2) ^ 2 = 2 := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log 2) = Real.log 2 := by push_cast; ring
        rw [this, Real.exp_log (by norm_num)]
      have hhalf : Real.exp ((1 / 2 : ℝ) * Real.log 2) = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
      rw [show -(1 / 2 : ℝ) * Real.log 2 = -((1 / 2 : ℝ) * Real.log 2) by ring,
        Real.exp_neg, hhalf]
    rw [h1, h2]
    ring
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    have : (1.4 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt2_lt : Real.sqrt 2 < (1.5 : ℝ) := by
    have : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hG3_gt_half : (1 / 2 : ℝ) < G₃.surv (Real.log 2) := by
    rw [hval3]; linarith
  have hGb_lt_half : G_bimod.surv (Real.log 2) < (1 / 2 : ℝ) := by
    rw [hval_bimod]
    have hinv : (Real.sqrt 2)⁻¹ < (1.4 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hsqrt2_gt
    nlinarith
  set denom := G₃.surv (Real.log 2) - G_bimod.surv (Real.log 2)
  have hdenom_pos : 0 < denom := by linarith
  set θ := (G₃.surv (Real.log 2) - 1 / 2) / denom
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hdenom_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
  set G₂ := convexMixLaw θ hθ0 hθ1 G_bimod G₃
  have hmean2 : mean G₂ = 1 := by
    rw [convexMixLaw_mean, hmean_bimod, hmean3]; ring
  have hmed2 : G₂.surv (Real.log 2) = 1 / 2 := by
    unfold G₂ convexMixLaw
    dsimp only
    have hne : G₃.surv (Real.log 2) - G_bimod.surv (Real.log 2) ≠ 0 := hdenom_pos.ne'
    simp only [θ, denom]
    field_simp [hne]
    ring
  have hθ_gt : (2 / 7 : ℝ) < θ := by
    rw [lt_div_iff₀ hdenom_pos]
    have hG3_lb : (0.595 : ℝ) < G₃.surv (Real.log 2) := by rw [hval3]; linarith
    have hinv_lb : (1.5 : ℝ)⁻¹ < (Real.sqrt 2)⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_lt
    have hGb_lb : (10 / 33 : ℝ) < G_bimod.surv (Real.log 2) := by
      rw [hval_bimod]
      nlinarith
    nlinarith
  have hG_bimod_deriv : HasDerivAt G_bimod.surv (-7 / 2 : ℝ) 0 := by
    unfold G_bimod convexMixLaw G_fast G_slow expLaw
    dsimp only
    have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-6 * t)) (-6) 0 := by
      have h := (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ) :
        HasDerivAt (fun t : ℝ => -6 * t) (-6) 0).exp
      simpa using h
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (-(1 / 2 : ℝ)) 0 := by
      have h := (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ)) :
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) 0).exp
      simpa using h
    refine ((hd1.const_mul (6 / 11 : ℝ)).add (hd2.const_mul (1 - (6 / 11 : ℝ)))).congr_deriv ?_
    ring
  have hG3_deriv : HasDerivAt G₃.surv 0 0 := by
    unfold G₃ erlangTwoLaw
    dsimp only
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2) 0 := by
      have h := (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ) :
        HasDerivAt (fun t : ℝ => -2 * t) (-2) 0).exp
      simpa using h
    refine (h1.mul h2).congr_deriv ?_
    simp
  have hG2_deriv : HasDerivAt G₂.surv (-(7 / 2 : ℝ) * θ) 0 := by
    unfold G₂ convexMixLaw
    dsimp only
    refine ((hG_bimod_deriv.const_mul θ).add (hG3_deriv.const_mul (1 - θ))).congr_deriv ?_
    ring
  have hG1_deriv : HasDerivAt G₁.surv (-1) 0 := by
    unfold G₁ expLaw
    dsimp only
    have h := (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ) :
      HasDerivAt (fun t : ℝ => -1 * t) (-1) 0).exp
    simpa using h
  have hG2_cont : Continuous G₂.surv := by
    unfold G₂ convexMixLaw G_bimod G_fast G_slow G₃ expLaw erlangTwoLaw
    fun_prop
  have hG3_cont : Continuous G₃.surv := by
    unfold G₃ erlangTwoLaw
    fun_prop
  have hG2_tm_deriv : ∀ lam : ℝ, HasDerivAt (transientMean lam G₂) lam 0 := by
    intro lam
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hG2_cont.intervalIntegrable 0 0)
      (hG2_cont.stronglyMeasurableAtFilter volume (nhds 0))
      hG2_cont.continuousAt
    rw [G₂.surv_zero] at hd
    unfold transientMean
    exact (hd.const_mul lam).congr_deriv (by ring)
  have hG3_tm_deriv : ∀ lam : ℝ, HasDerivAt (transientMean lam G₃) lam 0 := by
    intro lam
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hG3_cont.intervalIntegrable 0 0)
      (hG3_cont.stronglyMeasurableAtFilter volume (nhds 0))
      hG3_cont.continuousAt
    rw [G₃.surv_zero] at hd
    unfold transientMean
    exact (hd.const_mul lam).congr_deriv (by ring)
  have hE1_const : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → expectedPop N G₁ G₁ (N : ℝ) t = (N : ℝ) := by
    intro N t _
    unfold expectedPop transientMean G₁ expLaw
    dsimp only
    rw [intervalIntegral_exp_neg_mul one_pos t]
    ring
  have hE3_formula : ∀ (N : ℕ) (t : ℝ),
      expectedPop N G₃ G₃ (N : ℝ) t = (N : ℝ) + (N : ℝ) * t * Real.exp (-2 * t) := by
    intro N t
    unfold expectedPop transientMean
    rw [erlangTwoLaw_intervalIntegral t]
    unfold G₃ erlangTwoLaw
    dsimp only
    ring
  have hE_bimod_formula : ∀ (N : ℕ) (t : ℝ),
      expectedPop N G_bimod G_bimod (N : ℝ) t =
        (N : ℝ) - (5 * (N : ℝ) / 11) * (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-6 * t)) := by
    intro N t
    unfold expectedPop transientMean G_bimod convexMixLaw G_fast G_slow expLaw
    dsimp only
    have hint1 : IntervalIntegrable (fun s : ℝ => (6 / 11 : ℝ) * Real.exp (-6 * s)) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => (6 / 11 : ℝ) * Real.exp (-6 * s)).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ => (1 - (6 / 11 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * s))
        volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => (1 - (6 / 11 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * s)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_mul (by norm_num : (0 : ℝ) < 6) t,
      intervalIntegral_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) t]
    ring
  constructor
  · refine ⟨G₁, G₂, G₃, hmean1, hmean2, hmean3, hmed1, hmed2, ?_, ?_, ?_⟩
    · intro t _; simp [G₁, expLaw]
    · intro lam hlam
      by_contra hno
      push Not at hno
      have hall : ∀ t : ℝ, 0 ≤ t → transientMean lam G₁ t = transientMean lam G₂ t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp [transientMean]
        · exact hno t hpos
      have hsurv_eq := (part3_uniqueness G₁ G₂ lam hlam).mp hall
      have heq_nhds : G₁.surv =ᶠ[nhdsWithin 0 (Ici 0)] G₂.surv := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hsurv_eq t ht
      have hd1 := hG1_deriv.hasDerivWithinAt (s := Ici 0)
      have hd2 := hG2_deriv.hasDerivWithinAt (s := Ici 0)
      have hd1' : HasDerivWithinAt G₂.surv (-1) (Ici 0) 0 :=
        hd1.congr_of_eventuallyEq heq_nhds.symm (by rw [G₁.surv_zero, G₂.surv_zero])
      have huniq : (-1 : ℝ) = -(7 / 2 : ℝ) * θ :=
        (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd1' hd2
      linarith
    · intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hE2_deriv : HasDerivAt (expectedPop N G₂ G₂ (N : ℝ))
          ((N : ℝ) * (1 - (7 / 2 : ℝ) * θ)) 0 := by
        unfold expectedPop
        refine ((hG2_deriv.const_mul (N : ℝ)).add (hG2_tm_deriv (N : ℝ))).congr_deriv ?_
        ring
      have hv_neg : (N : ℝ) * (1 - (7 / 2 : ℝ) * θ) < 0 := by nlinarith
      have hE2_zero : expectedPop N G₂ G₂ (N : ℝ) 0 = (N : ℝ) := by
        simp [expectedPop, transientMean, G₂.surv_zero]
      have hE2_drop : ∃ t : ℝ, 0 < t ∧ expectedPop N G₂ G₂ (N : ℝ) t < (N : ℝ) := by
        have hslope := hE2_deriv.tendsto_slope_zero_right
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
            t⁻¹ • (expectedPop N G₂ G₂ (N : ℝ) (0 + t) - expectedPop N G₂ G₂ (N : ℝ) 0) < 0 :=
          hslope.eventually (Iio_mem_nhds hv_neg)
        obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
        simp only [zero_add, smul_eq_mul, hE2_zero] at ht_neg
        have hsub : expectedPop N G₂ G₂ (N : ℝ) t - (N : ℝ) < 0 := by
          have : 0 < t⁻¹ := inv_pos.mpr ht_pos
          nlinarith
        exact ⟨t, ht_pos, by linarith⟩
      have hE3_deriv : HasDerivAt (expectedPop N G₃ G₃ (N : ℝ)) (N : ℝ) 0 := by
        unfold expectedPop
        refine ((hG3_deriv.const_mul (N : ℝ)).add (hG3_tm_deriv (N : ℝ))).congr_deriv ?_
        ring
      refine ⟨hE1_const N,
        ⟨(N : ℝ) * (1 - (7 / 2 : ℝ) * θ), hv_neg, hE2_deriv.hasDerivWithinAt⟩,
        hE2_drop,
        hE3_deriv.hasDerivWithinAt,
        fun t ht => ?_⟩
      rw [hE3_formula N t]
      have hpos : 0 < (N : ℝ) * t * Real.exp (-2 * t) := by positivity
      linarith
  · refine ⟨G_bimod, ?_, hmean_bimod, ?_⟩
    · intro t _
      unfold G_bimod convexMixLaw G_fast G_slow expLaw
      dsimp only
      ring
    · intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have h0 : expectedPop N G_bimod G_bimod (N : ℝ) 0 = (N : ℝ) := by
        rw [hE_bimod_formula]; simp
      have hdip : ∀ t : ℝ, 0 < t → expectedPop N G_bimod G_bimod (N : ℝ) t < (N : ℝ) := by
        intro t ht
        rw [hE_bimod_formula]
        have hlt : Real.exp (-6 * t) < Real.exp (-(1 / 2 : ℝ) * t) :=
          Real.exp_lt_exp.mpr (by linarith)
        nlinarith
      have hnonmono : ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
          expectedPop N G_bimod G_bimod (N : ℝ) t₁ < expectedPop N G_bimod G_bimod (N : ℝ) t₂ := by
        refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
        rw [hE_bimod_formula, hE_bimod_formula]
        have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he_lt : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ) * 1) := by
          have hsq : Real.exp ((1 / 2 : ℝ) * 1) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hlt2 : Real.exp ((1 / 2 : ℝ) * 1) < 2 := by
            nlinarith [Real.exp_pos ((1 / 2 : ℝ) * 1)]
          have hinv := inv_strictAnti₀ (Real.exp_pos ((1 / 2 : ℝ) * 1)) hlt2
          rw [← Real.exp_neg] at hinv
          have heq1 : -((1 / 2 : ℝ) * 1) = -(1 / 2 : ℝ) * 1 := by ring
          rw [heq1] at hinv
          linarith
        have h2 : Real.exp (-6 * 1) < (1 / 64 : ℝ) := by
          rw [show (-6 : ℝ) * 1 = -((6 : ℕ) * (1 : ℝ)) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul]
          have hpow : (64 : ℝ) < (Real.exp 1) ^ 6 := by
            have : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
            linarith
          rw [show (1 / 64 : ℝ) = (64 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by norm_num) hpow
        have h3 : Real.exp (-(1 / 2 : ℝ) * 4) < (1 / 4 : ℝ) := by
          rw [show -(1 / 2 : ℝ) * 4 = -((2 : ℕ) * (1 : ℝ)) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul]
          have hpow : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by norm_num) hpow
        have h4 : (0 : ℝ) < Real.exp (-6 * 4) := Real.exp_pos _
        have hdiff : Real.exp (-(1 / 2 : ℝ) * 4) - Real.exp (-6 * 4) <
            Real.exp (-(1 / 2 : ℝ) * 1) - Real.exp (-6 * 1) := by
          calc
            Real.exp (-(1 / 2 : ℝ) * 4) - Real.exp (-6 * 4)
                < 1 / 4 - 0 := sub_lt_sub h3 h4
            _ < 1 / 2 - 1 / 64 := by norm_num
            _ < Real.exp (-(1 / 2 : ℝ) * 1) - Real.exp (-6 * 1) := sub_lt_sub h1 h2
        nlinarith
      have htend : Tendsto (expectedPop N G_bimod G_bimod (N : ℝ)) atTop (nhds (N : ℝ)) := by
        have hfun : expectedPop N G_bimod G_bimod (N : ℝ) =
            fun t => (N : ℝ) - (5 * (N : ℝ) / 11) * (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-6 * t)) :=
          funext (hE_bimod_formula N)
        rw [hfun]
        have he1 : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        have he2 : Tendsto (fun t : ℝ => Real.exp (-6 * t)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        simpa using ((he1.sub he2).const_mul (5 * (N : ℝ) / 11)).const_sub (N : ℝ)
      exact ⟨h0, hdip, hnonmono, htend⟩

/-! ### Section 5: Quantitative Convergence-Rate Bounds -/

private lemma part5_convergenceRates : QuantitativeConvergenceRates := by
  refine ⟨?_, ?_, ?_⟩
  · intro G lam hlam hint2 t ht
    have hdiff : lam * mean G - transientMean lam G t = lam * tailIntegral G t := by
      unfold transientMean
      rw [mean_eq_interval_add_tail G ht.le]
      ring
    have htail_le : tailIntegral G t ≤ (∫ s in Ioi (0 : ℝ), s * G.surv s) / t := by
      rw [le_div_iff₀ ht]
      unfold tailIntegral
      rw [mul_comm, ← integral_const_mul]
      have h1 : (∫ s in Ioi t, t * G.surv s) ≤ ∫ s in Ioi t, s * G.surv s := by
        refine setIntegral_mono_on
          ((G.integrableOn.mono_set (Ioi_subset_Ioi ht.le)).const_mul t)
          (hint2.mono_set (Ioi_subset_Ioi ht.le))
          measurableSet_Ioi fun s hs => ?_
        exact mul_le_mul_of_nonneg_right hs.out.le (G.nonneg s (le_trans ht.le hs.out.le))
      have h2 : (∫ s in Ioi t, s * G.surv s) ≤ ∫ s in Ioi (0 : ℝ), s * G.surv s := by
        refine setIntegral_mono_set hint2 ?_
          (Eventually.of_forall fun _ hx => lt_trans ht hx)
        exact (ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun s hs => mul_nonneg hs.out.le (G.nonneg s hs.out.le))
      exact le_trans h1 h2
    have hmean_bound : lam * mean G - transientMean lam G t ≤
        lam * (∫ s in Ioi (0 : ℝ), s * G.surv s) / t := by
      rw [hdiff, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htail_le hlam.le
    have htv_bound : tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)) ≤
        lam * (∫ s in Ioi (0 : ℝ), s * G.surv s) / t := by
      have hpart1 := (part1_insensitivity.2.2.2.2.1 G lam hlam).1 t ht.le
      exact (hpart1.1.trans hpart1.2).trans (by rwa [← hdiff])
    exact ⟨hmean_bound, htv_bound⟩
  · intro r lam hr hlam G hG
    have hmean : mean G = 1 / r := by
      unfold mean
      have heq : EqOn G.surv (fun s => Real.exp (-r * s)) (Ioi 0) := fun s hs => hG s hs.le
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_neg_mul_Ioi hr 0]
      simp
    refine ⟨hmean, fun t ht => ?_⟩
    have hdiff : lam * mean G - transientMean lam G t = lam * tailIntegral G t := by
      unfold transientMean
      rw [mean_eq_interval_add_tail G ht]
      ring
    rw [hdiff]
    unfold tailIntegral
    have heq : EqOn G.surv (fun s => Real.exp (-r * s)) (Ioi t) :=
      fun s hs => hG s (le_trans ht hs.out.le)
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_neg_mul_Ioi hr t]
    ring
  · intro w a b lam hw0 hw1 ha hb hlam G hG
    have hint_a : ∀ c : ℝ, IntegrableOn (fun s : ℝ => w * Real.exp (-a * s)) (Ioi c) :=
      fun c => (integrableOn_exp_mul_Ioi (by linarith) c).const_mul w
    have hint_b : ∀ c : ℝ, IntegrableOn (fun s : ℝ => (1 - w) * Real.exp (-b * s)) (Ioi c) :=
      fun c => (integrableOn_exp_mul_Ioi (by linarith) c).const_mul (1 - w)
    have htail : ∀ t : ℝ, 0 ≤ t →
        tailIntegral G t = w / a * Real.exp (-a * t) + (1 - w) / b * Real.exp (-b * t) := by
      intro t ht
      unfold tailIntegral
      have heq : EqOn G.surv
          (fun s => w * Real.exp (-a * s) + (1 - w) * Real.exp (-b * s)) (Ioi t) :=
        fun s hs => hG s (le_trans ht hs.out.le)
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        integral_add (hint_a t) (hint_b t),
        integral_const_mul, integral_const_mul,
        integral_exp_neg_mul_Ioi ha t, integral_exp_neg_mul_Ioi hb t]
      ring
    have hmean : mean G = w / a + (1 - w) / b := by
      have h0 := htail 0 le_rfl
      unfold mean
      unfold tailIntegral at h0
      rw [h0]
      simp
    have hexact : ∀ t : ℝ, 0 ≤ t →
        lam * mean G - transientMean lam G t =
          lam * (w / a * Real.exp (-a * t) + (1 - w) / b * Real.exp (-b * t)) := by
      intro t ht
      have hdiff : lam * mean G - transientMean lam G t = lam * tailIntegral G t := by
        unfold transientMean
        rw [mean_eq_interval_add_tail G ht]
        ring
      rw [hdiff, htail t ht]
    refine ⟨hmean, hexact, fun t ht => ?_⟩
    rw [hexact t ht, hmean]
    have ha_min : Real.exp (-a * t) ≤ Real.exp (-min a b * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left a b])
    have hb_min : Real.exp (-b * t) ≤ Real.exp (-min a b * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right a b])
    have hwa : 0 ≤ w / a := div_nonneg hw0 ha.le
    have hwb : 0 ≤ (1 - w) / b := div_nonneg (sub_nonneg.mpr hw1) hb.le
    have hsum_le :
        w / a * Real.exp (-a * t) + (1 - w) / b * Real.exp (-b * t) ≤
          (w / a + (1 - w) / b) * Real.exp (-min a b * t) := by
      nlinarith
    nlinarith

end OMA.S_mo_154517_Proof

theorem OMA.solution : type_of% @OMA.S_mo_154517.main :=
  ⟨OMA.S_mo_154517_Proof.part1_insensitivity,
   OMA.S_mo_154517_Proof.part2_transientAndStationary,
   OMA.S_mo_154517_Proof.part3_uniqueness,
   OMA.S_mo_154517_Proof.part4_counterexamples,
   OMA.S_mo_154517_Proof.part5_convergenceRates⟩
