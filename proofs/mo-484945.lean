import OMAStatements.S_mo_484945

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace OMA.MO484945

/-- Almost-everywhere boundedness forces a uniform bound in probability on a neighborhood of zero. -/
private theorem bounded_near_zero {E X : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : E → ℕ → X → ℝ)
    (hsub : ∀ f g n x, T (f - g) n x = T f n x - T g n x)
    (hcont : ∀ n x, Continuous fun f => T f n x)
    (hmeas : ∀ f n, Measurable (T f n))
    (hb : ∀ f, ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n, ‖T f n x‖ ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, ∀ f, ‖f‖ < ε →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {x | ∀ n, ‖T f n x‖ ≤ B} := by
  classical
  let S (f : E) (N : ℕ) : Set X := {x | ∀ n, ‖T f n x‖ ≤ N}
  have hSm (f : E) (N : ℕ) : MeasurableSet (S f N) := by
    rw [show S f N = ⋂ n, {x | ‖T f n x‖ ≤ (N : ℝ)} by ext x; simp [S]]
    exact MeasurableSet.iInter fun n => measurableSet_le (hmeas f n).norm measurable_const
  let G (N : ℕ) : Set E := {f | ENNReal.ofReal (3 / 4 : ℝ) ≤ μ (S f N)}
  have hG (N : ℕ) : IsClosed (G N) := by
    apply IsSeqClosed.isClosed
    intro u f hu hlim
    let D (k : ℕ) : Set X := ⋃ j ≥ k, S (u j) N
    have hD (k : ℕ) : MeasurableSet (D k) :=
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hSm (u j) N
    have hDa : Antitone D := fun _ _ hij => iUnion₂_mono' fun j hj => ⟨j, hij.trans hj, rfl.subset⟩
    have hle (k : ℕ) : ENNReal.ofReal (3 / 4 : ℝ) ≤ μ (D k) :=
      (hu k).trans (measure_mono (subset_iUnion₂ k le_rfl))
    have hDS : (⋂ k, D k) ⊆ S f N := by
      intro x hx n
      by_contra! hbad
      have he := ((hcont n x).continuousAt.tendsto.comp hlim).norm
      obtain ⟨k, hk⟩ := eventually_atTop.mp (he.eventually (eventually_gt_nhds hbad))
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx k)
      exact (not_lt_of_ge (hjx n)) (hk j hj)
    change ENNReal.ofReal (3 / 4 : ℝ) ≤ μ (S f N)
    refine le_trans ?_ (measure_mono hDS)
    rw [hDa.measure_iInter (fun k => (hD k).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hle
  have hcover : (⋃ N, G N) = univ := by
    apply eq_univ_of_forall
    intro f
    have hSu : μ (⋃ N, S f N) = 1 := by
      have he : ∀ᵐ x ∂μ, x ∈ ⋃ N, S f N := by simpa [S] using hb f
      exact ((ae_iff_measure_eq (MeasurableSet.iUnion (hSm f)).nullMeasurableSet).mp he).trans measure_univ
    have hmono : Monotone (S f) := fun _ _ h _ hx n => (hx n).trans (by exact_mod_cast h)
    rw [hmono.measure_iUnion] at hSu
    have hlt : ENNReal.ofReal (3 / 4 : ℝ) < ⨆ N, μ (S f N) := by
      rw [hSu]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
    exact mem_iUnion.mpr ⟨N, hN.le⟩
  obtain ⟨N, g, hg⟩ := nonempty_interior_of_iUnion_of_closed hG hcover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg)
  have hgG : g ∈ G N := interior_subset hg
  refine ⟨ε, hε, 2 * (N : ℝ), fun f hf => ?_⟩
  have hfg : f + g ∈ G N := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hf)
  have hcap : S (f + g) N ∩ S g N ⊆ {x | ∀ n, ‖T f n x‖ ≤ 2 * (N : ℝ)} := by
    rintro x ⟨hx, hy⟩ n
    simpa only [add_sub_cancel_right, two_mul] using
      (calc
        ‖T ((f + g) - g) n x‖ = ‖T (f + g) n x - T g n x‖ := by rw [hsub]
        _ ≤ ‖T (f + g) n x‖ + ‖T g n x‖ := norm_sub_le _ _
        _ ≤ (N : ℝ) + N := add_le_add (hx n) (hy n))
  refine le_trans ?_ (measure_mono hcap)
  have hi := measure_union_add_inter (μ := μ) (S (f + g) N) (hSm g N)
  have hu : μ (S (f + g) N ∪ S g N) ≤ 1 := by simpa using (measure_mono (μ := μ) (subset_univ (S (f + g) N ∪ S g N)))
  change ENNReal.ofReal (3 / 4 : ℝ) ≤ μ (S g N) at hgG
  change ENNReal.ofReal (3 / 4 : ℝ) ≤ μ (S (f + g) N) at hfg
  have ha : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (3 / 4 : ℝ) ≤ 1 + μ (S (f + g) N ∩ S g N) :=
    (add_le_add hfg hgG).trans (hi.symm.le.trans (add_le_add_left hu _))
  have hn : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [← hn] at ha
  exact (ENNReal.add_le_add_iff_left (by simp)).mp ha

open OMA.S_mo_484945

private noncomputable def cutKernel {d : ℕ} (j : Fin (d + 1)) (r : ℝ) (x y : Space d) : ℝ :=
  if r < ‖y - x‖ then (y j - x j) / ‖x - y‖ ^ (d + 1) else 0

private theorem measurable_cutKernel {d : ℕ} (j : Fin (d + 1)) (r : ℝ) :
    Measurable (fun p : Space d × Space d => cutKernel j r p.1 p.2) := by
  classical
  unfold cutKernel
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

private theorem norm_cutKernel {d : ℕ} (j : Fin (d + 1)) {r : ℝ} (hr : 0 < r)
    (x y : Space d) : ‖cutKernel j r x y‖ ≤ (r ^ d)⁻¹ := by
  unfold cutKernel
  split_ifs with h
  · have hxy : 0 < ‖y - x‖ := hr.trans h
    rw [norm_sub_rev x y, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
    calc
      ‖y j - x j‖ / (‖y - x‖ ^ d * ‖y - x‖)
          ≤ ‖y - x‖ / (‖y - x‖ ^ d * ‖y - x‖) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact PiLp.norm_apply_le (y - x) j
      _ = (‖y - x‖ ^ d)⁻¹ := by field_simp
      _ ≤ (r ^ d)⁻¹ := by
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le h.le d)
  · simpa using (inv_nonneg.mpr (pow_nonneg hr.le d))

private theorem truncated_eq_integral {d : ℕ} (j : Fin (d + 1))
    (f : Space d → ℝ) (x : Space d) (r : ℝ) :
    truncated j f x r = ∫ y, f y * cutKernel j r x y := by
  rw [truncated, ← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  congr 1
  funext y
  by_cases h : r < ‖y - x‖
  · simp [cutKernel, h, Set.indicator_of_mem, mul_div_assoc]
  · simp [cutKernel, h, Set.indicator_of_notMem]

private theorem dim_zero (j : Fin 1) (f : Space 0 → ℝ) (hf : Integrable f) (x : Space 0) :
    ∃ l : ℝ, Tendsto (truncated j f x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  refine ⟨∫ y, f y * cutKernel j 0 x y, ?_⟩
  have heq : (fun r => truncated j f x r) = (fun r => ∫ y, f y * cutKernel j r x y) :=
    funext (truncated_eq_integral j f x)
  change Tendsto (fun r => truncated j f x r) _ _
  rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · exact Eventually.of_forall fun r => hf.aestronglyMeasurable.mul
      ((measurable_cutKernel j r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact Eventually.of_forall fun y => by
      simpa [norm_mul] using mul_le_mul_of_nonneg_left
        (norm_cutKernel j (show 0 < r from hr) x y) (norm_nonneg (f y))
  · exact hf.norm
  · refine Eventually.of_forall fun y => ?_
    by_cases h : y = x
    · subst y
      simp [cutKernel]
    · have hp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ‖y - x‖ :=
        nhdsWithin_le_nhds (eventually_lt_nhds hp)
      exact tendsto_const_nhds.congr' (he.mono fun r hr => by simp [cutKernel, hp, hr])

open ProbabilityTheory

private abbrev Plane := Space 1
private abbrev Digit := Fin 2 → Bool
private abbrev Address := ℕ → Digit

private noncomputable def scale (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n
private noncomputable def radius (n : ℕ) : ℝ := (3 / 2) * scale n

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
private theorem scale_succ (n : ℕ) : scale (n + 1) = scale n / 4 := by
  simp [scale, pow_succ, div_eq_mul_inv]
private theorem scale_anti : Antitone scale := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

private noncomputable def digit (b : Bool) : ℝ := if b then 3 / 4 else 0
private theorem digit_nonneg (b : Bool) : 0 ≤ digit b := by cases b <;> norm_num [digit]
private theorem digit_le (b : Bool) : digit b ≤ 3 / 4 := by cases b <;> norm_num [digit]

/-- The digit series and product probability are adapted from the Cantor construction of
    Vaios Laschos in mo-372345.lean. -/
private noncomputable def coord (a : Address) (i : Fin 2) : ℝ :=
  ∑' n, digit (a n i) * scale n

private theorem summable_digit (a : Address) (i : Fin 2) :
    Summable (fun n => digit (a n i) * scale n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (digit_nonneg _) (scale_pos _).le)
    (fun n => mul_le_mul_of_nonneg_right (digit_le _) (scale_pos _).le)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ))
      (by norm_num)).mul_left (3/4))

private theorem coord_bounds (a : Address) (i : Fin 2) : 0 ≤ coord a i ∧ coord a i ≤ 1 := by
  constructor
  · exact tsum_nonneg fun n => mul_nonneg (digit_nonneg _) (scale_pos _).le
  · unfold coord
    calc
      _ ≤ ∑' n, (3 / 4 : ℝ) * scale n :=
        (summable_digit a i).tsum_le_tsum
          (fun n => mul_le_mul_of_nonneg_right (digit_le _) (scale_pos _).le)
          ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ))
            (by norm_num)).mul_left (3/4))
      _ = 1 := by
        rw [tsum_mul_left]
        unfold scale
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private theorem coord_split (a : Address) (i : Fin 2) (n : ℕ) :
    coord a i = (∑ k ∈ Finset.range n, digit (a k i) * scale k) +
      scale n * coord (fun k => a (k + n)) i := by
  unfold coord
  rw [← (summable_digit a i).sum_add_tsum_nat_add n, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  unfold scale
  rw [pow_add]
  ring

private theorem coord_step (a : Address) (i : Fin 2) :
    coord a i = digit (a 0 i) + coord (fun k => a (k + 1)) i / 4 := by
  rw [coord_split a i 1]
  norm_num [scale]
  ring

private noncomputable def code (a : Address) : Plane := WithLp.toLp 2 (coord a)

private theorem measurable_code : Measurable code := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  apply Measurable.tsum
  intro n
  exact ((measurable_of_finite digit).comp ((measurable_pi_apply i).comp
    (measurable_pi_apply n))).mul_const _

private def Pref (a b : Address) (n : ℕ) : Prop := ∀ k < n, a k = b k

private theorem coord_diff {a b : Address} {n : ℕ} (h : Pref a b n) (i : Fin 2) :
    code b i - code a i = scale n *
      (coord (fun k => b (k + n)) i - coord (fun k => a (k + n)) i) := by
  change coord b i - coord a i = _
  rw [coord_split b i n, coord_split a i n]
  have he : (∑ k ∈ Finset.range n, digit (a k i) * scale k) =
      ∑ k ∈ Finset.range n, digit (b k i) * scale k :=
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]
  rw [he]
  ring

private theorem geom_upper {a b : Address} {n : ℕ} (h : Pref a b n) :
    ‖code b - code a‖ < radius n := by
  have hc (i : Fin 2) : |code b i - code a i| ≤ scale n := by
    rw [coord_diff h i, abs_mul, abs_of_pos (scale_pos n)]
    have ha := coord_bounds (fun k => a (k + n)) i
    have hb := coord_bounds (fun k => b (k + n)) i
    exact mul_le_of_le_one_right (scale_pos n).le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hs : ‖code b - code a‖ ^ 2 ≤ 2 * scale n ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (code b 0 - code a 0) ^ 2 + (code b 1 - code a 1) ^ 2 ≤ _
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    simp only [sq_abs] at h0 h1
    linarith
  by_contra! hc
  have hr : 0 < radius n := by unfold radius; exact mul_pos (by norm_num) (scale_pos n)
  have hh := pow_le_pow_left₀ hr.le hc 2
  unfold radius at hh
  nlinarith [sq_pos_of_pos (scale_pos n)]

private theorem geom_lower {a b : Address} {n : ℕ} (h : Pref a b n) (hne : a n ≠ b n) :
    scale n / 2 ≤ ‖code b - code a‖ := by
  obtain ⟨i, hi⟩ : ∃ i, a n i ≠ b n i := by
    by_contra! ht
    exact hne (funext ht)
  have hcoord : scale n / 2 ≤ |code b i - code a i| := by
    rw [coord_diff h i, abs_mul, abs_of_pos (scale_pos n)]
    have ha := coord_bounds (fun k => a ((k + 1) + n)) i
    have hb := coord_bounds (fun k => b ((k + 1) + n)) i
    rw [coord_step (fun k => b (k + n)), coord_step (fun k => a (k + n))]
    simp only [zero_add]
    have hc : (1/2 : ℝ) ≤ |digit (b n i) + coord (fun k => b (k + 1 + n)) i / 4 -
        (digit (a n i) + coord (fun k => a (k + 1 + n)) i / 4)| := by
      cases h₁ : a n i <;> cases h₂ : b n i <;> simp_all [digit] <;>
        first | exact le_trans (by linarith) (le_abs_self _) |
          exact le_trans (by linarith) (neg_le_abs _)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc (scale_pos n).le
  exact hcoord.trans (PiLp.norm_apply_le (code b - code a) i)

private theorem pref_iff_dist (a b : Address) (n : ℕ) :
    Pref a b n ↔ ‖code b - code a‖ ≤ radius n := by
  refine ⟨fun h => (geom_upper h).le, fun h => ?_⟩
  by_contra! hn
  have hex : ∃ k, ¬ a k = b k := by
    rcases (show ∃ k < n, a k ≠ b k by simpa [Pref] using hn) with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let k := Nat.find hex
  have hk : k < n := by
    rcases (show ∃ j < n, a j ≠ b j by simpa [Pref] using hn) with ⟨j, hj, hne⟩
    exact (Nat.find_min' hex hne).trans_lt hj
  have hl := geom_lower (a := a) (b := b)
    (fun j hj => not_not.mp (Nat.find_min hex hj)) (Nat.find_spec hex)
  have hs := scale_anti (show k + 1 ≤ n by omega)
  rw [scale_succ] at hs
  unfold radius at h
  linarith [scale_pos k]

private noncomputable def digitLaw : Measure Digit := uniformOn univ
private instance : IsProbabilityMeasure digitLaw := by unfold digitLaw; infer_instance
private noncomputable def law : Measure Address := Measure.infinitePi fun _ : ℕ => digitLaw
private instance : IsProbabilityMeasure law := by unfold law; infer_instance
private noncomputable def cantor : Measure Plane := Measure.map code law
private instance : IsProbabilityMeasure cantor :=
  Measure.isProbabilityMeasure_map measurable_code.aemeasurable

private theorem radius_pos (n : ℕ) : 0 < radius n :=
  mul_pos (by norm_num) (scale_pos n)

private theorem radius_tendsto : Tendsto radius atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall radius_pos⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) < 1)
  unfold radius scale
  simpa using h.const_mul (3/2 : ℝ)

private noncomputable def K (n : ℕ) (x y : Plane) : ℝ := cutKernel (d := 1) 0 (radius n) x y

private theorem measurable_K (n : ℕ) : Measurable (fun p : Plane × Plane => K n p.1 p.2) :=
  measurable_cutKernel (d := 1) 0 _

private theorem measurable_Kx (n : ℕ) (x : Plane) : Measurable (K n x) := by
  unfold K cutKernel
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

private theorem norm_K (n : ℕ) (x y : Plane) : ‖K n x y‖ ≤ (radius n)⁻¹ := by
  simpa [K] using norm_cutKernel (d := 1) 0 (radius_pos n) x y

private noncomputable abbrev Density := Plane →₁[(volume : Measure Plane)] ℝ

private noncomputable def T (f : Density) (n : ℕ) (x : Plane) : ℝ :=
  ∫ y, f y * K n x y

private theorem T_integrable (f : Density) (n : ℕ) (x : Plane) :
    Integrable fun y => f y * K n x y :=
  (L1.integrable_coeFn f).mul_bdd (measurable_Kx n x).aestronglyMeasurable
    (Eventually.of_forall (norm_K n x))

private theorem T_sub (f g : Density) (n : ℕ) (x : Plane) :
    T (f - g) n x = T f n x - T g n x := by
  unfold T
  rw [← integral_sub (T_integrable f n x) (T_integrable g n x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with y h
  rw [h]
  exact sub_mul _ _ _

private theorem T_smul (c : ℝ) (f : Density) (n : ℕ) (x : Plane) :
    T (c • f) n x = c * T f n x := by
  unfold T
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y h
  simp [h, mul_assoc]

private theorem measurable_T (f : Density) (n : ℕ) : Measurable (T f n) :=
  StronglyMeasurable.measurable <| StronglyMeasurable.integral_prod_right' (ν := volume) <|
    (((L1.stronglyMeasurable_coeFn f).measurable.comp measurable_snd).mul
      (measurable_K n)).stronglyMeasurable

private theorem T_bound (f : Density) (n : ℕ) (x : Plane) :
    ‖T f n x‖ ≤ (radius n)⁻¹ * ‖f‖ := by
  unfold T
  refine (norm_integral_le_integral_norm _).trans ?_
  have hf := L1.integrable_coeFn f
  rw [L1.norm_def, ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, ← integral_const_mul]
  apply integral_mono (T_integrable f n x).norm (hf.norm.const_mul _)
  intro y
  change ‖f y * K n x y‖ ≤ (radius n)⁻¹ * ‖f y‖
  rw [norm_mul, mul_comm]
  gcongr
  exact norm_K n x y

private theorem continuous_T (n : ℕ) (x : Plane) : Continuous fun f => T f n x := by
  let C : ℝ≥0 := ⟨(radius n)⁻¹, inv_nonneg.mpr (radius_pos n).le⟩
  apply (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← T_sub]
  exact T_bound _ _ _

private theorem continuousAt_K (n : ℕ) (x y : Plane) (h : ‖y - x‖ ≠ radius n) :
    ContinuousAt (K n x) y := by
  rcases lt_or_gt_of_ne h with hl | hg
  · have he : ∀ᶠ z in 𝓝 y, ‖z - x‖ < radius n :=
      (show ContinuousAt (fun z : Plane => ‖z - x‖) y by fun_prop).eventually_lt
        continuousAt_const hl
    exact (continuousAt_const (y := (0 : ℝ))).congr (he.mono fun z hz => by simp [K, cutKernel, hz.not_gt])
  · have he : ∀ᶠ z in 𝓝 y, radius n < ‖z - x‖ :=
      continuousAt_const.eventually_lt
        (show ContinuousAt (fun z : Plane => ‖z - x‖) y by fun_prop) hg
    have hs : ‖x - y‖ ^ (1 + 1 : ℕ) ≠ 0 := by
      rw [norm_sub_rev]
      exact pow_ne_zero _ (ne_of_gt ((radius_pos n).trans hg))
    have hc : ContinuousAt (fun z : Plane => (z 0 - x 0) / ‖x - z‖ ^ (1 + 1 : ℕ)) y :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hs
    exact hc.congr (he.mono fun z hz => by simp [K, cutKernel, hz])

open scoped ProbabilityTheory

private noncomputable def noise (k : ℕ) : Measure Plane :=
  (volume : Measure Plane)[| Metric.ball 0 (radius k)]

private instance noise_prob (k : ℕ) : IsProbabilityMeasure (noise k) := by
  apply cond_isProbabilityMeasure_of_finite
  · exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (radius_pos k))).ne'
  · exact measure_ball_lt_top.ne

private noncomputable def smooth (ν : Measure Plane) (k : ℕ) : Measure Plane :=
  Measure.conv ν (noise k)

private instance smooth_prob (ν : Measure Plane) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (smooth ν k) := by
  unfold smooth Measure.conv
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem smooth_ac (ν : Measure Plane) (k : ℕ) : smooth ν k ≪ volume :=
  Measure.conv_absolutelyContinuous cond_absolutelyContinuous

private theorem integral_K_bdd (ν : Measure Plane) [IsProbabilityMeasure ν] (n : ℕ)
    (x : Plane) : Integrable (K n x) ν :=
  (integrable_const ((radius n)⁻¹)).mono' (measurable_Kx n x).aestronglyMeasurable
    (Eventually.of_forall (norm_K n x))

private theorem smooth_limit (ν : Measure Plane) [IsProbabilityMeasure ν] (n : ℕ) (x : Plane)
    (h : ∀ᵐ y ∂ν, ‖y - x‖ ≠ radius n) :
    Tendsto (fun k => ∫ y, K n x y ∂smooth ν k) atTop (𝓝 (∫ y, K n x y ∂ν)) := by
  let F (k : ℕ) (z : Plane) := ∫ w, K n x (z + w) ∂noise k
  have hm : ∀ k : ℕ, Measurable (fun p : Plane × Plane => K n x (p.1 + p.2)) :=
    fun _ => (measurable_Kx n x).comp (by fun_prop)
  have heq (k : ℕ) : (∫ y, K n x y ∂smooth ν k) = ∫ z, F k z ∂ν := by
    unfold smooth Measure.conv
    rw [integral_map (by fun_prop) (measurable_Kx n x).aestronglyMeasurable]
    exact integral_prod _ ((integrable_const ((radius n)⁻¹)).mono'
      (hm k).aestronglyMeasurable (Eventually.of_forall fun p => norm_K n x (p.1 + p.2)))
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (radius n)⁻¹)
  · exact Eventually.of_forall fun k =>
      (StronglyMeasurable.integral_prod_right' (ν := noise k) (hm k).stronglyMeasurable).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun z => by
      unfold F
      simpa using (norm_integral_le_of_norm_le_const
        (μ := noise k) (Eventually.of_forall fun w => norm_K n x (z + w)))
  · exact integrable_const _
  · filter_upwards [h] with z hz
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (continuousAt_K n x z hz)
      (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (radius_tendsto.eventually (nhdsWithin_le_nhds (eventually_lt_nhds hδ)))
    refine ⟨N, fun k hk => ?_⟩
    have hint : Integrable (fun w => K n x (z + w)) (noise k) :=
      (integrable_const ((radius n)⁻¹)).mono'
        ((measurable_Kx n x).comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun w => norm_K n x (z + w))
    have hb : ∀ᵐ w ∂noise k, ‖K n x (z + w) - K n x z‖ ≤ ε / 2 := by
      filter_upwards [ae_cond_mem (μ := (volume : Measure Plane)) Metric.isOpen_ball.measurableSet] with w hw
      have hdist : dist (z + w) z < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w‖ < radius k).trans (hN k hk)
      exact (by simpa [dist_eq_norm] using hclose hdist : ‖K n x (z + w) - K n x z‖ < ε / 2).le
    rw [dist_eq_norm]
    have hle := norm_integral_le_of_norm_le_const (μ := noise k) hb
    rw [integral_sub hint (integrable_const _)] at hle
    exact (by simpa [F] using hle : ‖F k z - K n x z‖ ≤ ε / 2).trans_lt (by linarith)

private noncomputable def densityOf (ν : Measure Plane) [IsProbabilityMeasure ν] : Density :=
  Measure.integrable_toReal_rnDeriv.toL1 (fun y => (ν.rnDeriv volume y).toReal)

private theorem norm_densityOf (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : ν ≪ volume) :
    ‖densityOf ν‖ = 1 := by
  rw [densityOf, Integrable.norm_toL1_eq_lintegral_enorm]
  change (∫⁻ y, ‖(ν.rnDeriv volume y).toReal‖ₑ).toReal = 1
  have he : (fun y => ‖(ν.rnDeriv volume y).toReal‖ₑ) =ᵐ[volume] ν.rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_lt_top ν volume] with y hy
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  rw [lintegral_congr_ae he, Measure.lintegral_rnDeriv hν, measure_univ, ENNReal.toReal_one]

private theorem T_densityOf (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    (n : ℕ) (x : Plane) : T (densityOf ν) n x = ∫ y, K n x y ∂ν := by
  unfold T densityOf
  calc
    _ = ∫ y, (ν.rnDeriv volume y).toReal * K n x y :=
      integral_congr_ae (Measure.integrable_toReal_rnDeriv.coeFn_toL1.mono
        fun y hy => by rw [hy])
    _ = _ := integral_rnDeriv_smul hν

private theorem digitLaw_singleton (a : Digit) : digitLaw {a} = (1 / 4 : ℝ≥0∞) := by
  rw [digitLaw, uniformOn_univ, Measure.count_singleton, Fintype.card_fun]
  simp

private def cylinder (s : Finset ℕ) (a : Address) : Set Address :=
  (↑s : Set ℕ).pi (fun i => {a i})

private theorem mem_cylinder {s : Finset ℕ} {a b : Address} :
    b ∈ cylinder s a ↔ ∀ i ∈ s, b i = a i := by simp [cylinder, Set.pi]

private theorem measurable_cylinder (s : Finset ℕ) (a : Address) : MeasurableSet (cylinder s a) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

private theorem law_cylinder (s : Finset ℕ) (a : Address) :
    law (cylinder s a) = (1 / 4 : ℝ≥0∞) ^ s.card := by
  rw [law, cylinder, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [digitLaw_singleton]

private theorem pref_cylinder (a : Address) (n : ℕ) :
    {b | Pref a b n} = cylinder (Finset.range n) a := by
  ext b
  simp [Pref, mem_cylinder, eq_comm]

private theorem law_pref (a : Address) (n : ℕ) :
    law {b | Pref a b n} = ENNReal.ofReal (scale n) := by
  rw [pref_cylinder, law_cylinder, Finset.card_range, scale,
    ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  simp

private theorem cantor_ball_bound {x : Plane} {δ : ℝ} {n : ℕ} (h : 2 * δ ≤ radius n) :
    cantor (Metric.closedBall x δ) ≤ ENNReal.ofReal (scale n) := by
  rw [cantor, Measure.map_apply measurable_code Metric.isClosed_closedBall.measurableSet]
  let S := code ⁻¹' Metric.closedBall x δ
  change law S ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha⟩ := hs
    rw [← law_pref a n]
    apply measure_mono
    intro b hb
    apply (pref_iff_dist a b n).mpr
    have ha' : dist (code a) x ≤ δ := ha
    have hb' : dist (code b) x ≤ δ := hb
    rw [← dist_eq_norm]
    have ht := dist_triangle (code b) x (code a)
    rw [dist_comm x (code a)] at ht
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, measure_empty]
    exact zero_le

private theorem cantor_small (s : Set Plane) (hs : Metric.ediam s ≤ ENNReal.ofReal (1/2)) :
    cantor s ≤ 8 * Metric.ediam s := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx⟩ := hn
    let δ := (Metric.ediam s).toReal
    have hdtop : Metric.ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    have hδ : ENNReal.ofReal δ = Metric.ediam s := ENNReal.ofReal_toReal hdtop
    have hδle : δ ≤ 1/2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      rwa [hδ]
    have hsub : s ⊆ Metric.closedBall x δ := by
      intro y hy
      apply Metric.mem_closedBall.mpr
      have he := (Metric.ediam_le_iff.mp (le_rfl : Metric.ediam s ≤ Metric.ediam s)) y hy x hx
      rw [edist_dist, ← hδ] at he
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
    by_cases hz : δ = 0
    · rw [← hδ, hz, ENNReal.ofReal_zero, mul_zero]
      have hbound (n : ℕ) : cantor s ≤ ENNReal.ofReal (scale n) :=
        (measure_mono hsub).trans (cantor_ball_bound (by rw [hz, mul_zero]; exact (radius_pos n).le))
      have hlim : Tendsto (fun n => ENNReal.ofReal (scale n)) atTop (𝓝 0) := by
        unfold scale
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
            (by norm_num : (1/4 : ℝ) < 1))
      exact ge_of_tendsto' hlim hbound
    · have hp : 0 < δ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      have hex : ∃ n, radius n < 2 * δ := by
        have he : ∀ᶠ n in atTop, radius n < 2 * δ :=
          radius_tendsto.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by positivity)))
        exact he.exists
      let m := Nat.find hex
      have hm : radius m < 2 * δ := Nat.find_spec hex
      have hm0 : m ≠ 0 := by
        intro he
        rw [he] at hm
        norm_num [radius, scale] at hm
        linarith
      let n := m - 1
      have hmn : n + 1 = m := by omega
      have hnd : 2 * δ ≤ radius n :=
        le_of_not_gt (Nat.find_min hex (by omega : n < m))
      have hs8 : scale n ≤ 8 * δ := by
        rw [← hmn, radius, scale_succ] at hm
        linarith
      calc
        cantor s ≤ ENNReal.ofReal (scale n) :=
          (measure_mono hsub).trans (cantor_ball_bound hnd)
        _ ≤ 8 * Metric.ediam s := by
          rw [← hδ, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal hs8
  · rw [not_nonempty_iff_eq_empty.mp hn, measure_empty]
    exact zero_le

private theorem cantor_ac : cantor ≪ Measure.hausdorffMeasure (1 : ℝ) := by
  have hdom : (8 : ℝ≥0∞)⁻¹ • cantor ≤ Measure.hausdorffMeasure (1 : ℝ) := by
    apply Measure.le_hausdorffMeasure 1 _ (ENNReal.ofReal (1/2)) (by positivity)
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_one]
    refine (mul_le_mul_right (cantor_small s hs) _).trans ?_
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
  intro s hs
  have he := measure_mono_null (μ := (8 : ℝ≥0∞)⁻¹ • cantor) (subset_rfl : s ⊆ s)
    (le_antisymm ((Measure.le_iff'.mp hdom) s |>.trans_eq hs) zero_le)
  rwa [Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (by norm_num)] at he

private theorem radius_succ (n : ℕ) : radius (n+1) = radius n / 4 := by
  simp only [radius, scale_succ]
  ring

private theorem boundary_avoided (a b : Address) (n : ℕ) :
    ‖code b - code a‖ ≠ radius n := by
  intro h
  exact (geom_upper ((pref_iff_dist a b n).mpr h.le)).ne h

private noncomputable def raw (a b : Address) : ℝ :=
  (code b 0 - code a 0) / ‖code b - code a‖^2

private noncomputable def jumpValue (a b : Address) (n : ℕ) : ℝ := by
  classical
  exact if Pref a b n ∧ ¬ Pref a b (n+1) then raw a b else 0

private theorem K_jump (a b : Address) (n : ℕ) :
    K (n+1) (code a) (code b) - K n (code a) (code b) = jumpValue a b n := by
  classical
  simp only [K, cutKernel, norm_sub_rev (code a) (code b), jumpValue]
  by_cases h : Pref a b n
  · have hu := (geom_upper h).le
    by_cases hs : Pref a b (n+1)
    · simp [not_lt_of_ge hu, not_lt_of_ge (geom_upper hs).le, hs]
    · have hl : radius (n+1) < ‖code b - code a‖ :=
        lt_of_not_ge fun ht => hs ((pref_iff_dist a b (n+1)).mpr ht)
      simp [hl, not_lt_of_ge hu, h, hs, raw]
  · have hl : radius n < ‖code b - code a‖ :=
      lt_of_not_ge fun ht => h ((pref_iff_dist a b n).mpr ht)
    have hl' : radius (n+1) < ‖code b - code a‖ := by
      rw [radius_succ]
      linarith [radius_pos n]
    simp [hl, hl', h]

private def blank : Digit := fun _ => false
private def rightDigit : Digit := fun _ => true

private theorem rightDigit_ne : rightDigit ≠ blank := by
  intro h
  have he := congrFun h (0 : Fin 2)
  simp [blank, rightDigit] at he

private theorem small_coord (a : Address) (n : ℕ)
    (hz : ∀ j < 4, a (j+n) = blank) (i : Fin 2) :
    coord (fun j => a (j+n)) i ≤ 1 / 256 := by
  rw [coord_split _ i 4]
  have he : ∑ k ∈ Finset.range 4, digit (a (k+n) i) * scale k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz k (Finset.mem_range.mp hk)]
    simp [blank, digit]
  rw [he, zero_add]
  have hh := (coord_bounds (fun k => a (k+4+n)) i).2
  norm_num [scale]
  linarith

private theorem raw_lower {a b : Address} {n : ℕ} (h : Pref a b n)
    (hd : ¬ Pref a b (n+1)) (hz : ∀ j < 4, a (j+n) = blank) :
    -(1 / (64 * scale n)) ≤ raw a b := by
  have hne : a n ≠ b n := by
    intro he
    apply hd
    intro k hk
    by_cases hkn : k = n
    · simpa [hkn] using he
    · exact h k (by omega)
  have hl := geom_lower h hne
  have hp := scale_pos n
  have he : 0 < ‖code b - code a‖ := by linarith
  have hd2 : scale n ^ 2 / 4 ≤ ‖code b - code a‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ scale n / 2) hl 2
    linarith
  have hc : -(scale n / 256) ≤ code b 0 - code a 0 := by
    rw [coord_diff h]
    have hh := small_coord a n hz 0
    have hb := (coord_bounds (fun j => b (j+n)) 0).1
    have hm := mul_le_mul_of_nonneg_left
      (show -(1/256 : ℝ) ≤ coord (fun j => b (j+n)) 0 - coord (fun j => a (j+n)) 0 by linarith)
      hp.le
    linarith
  unfold raw
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ -(1 / (64 * scale n)) * (scale n ^ 2 / 4) :=
      mul_le_mul_of_nonpos_left hd2 (neg_nonpos.mpr (by positivity))
    _ = -(scale n / 256) := by field_simp; norm_num
    _ ≤ _ := hc

private theorem raw_right {a b : Address} {n : ℕ} (h : Pref a b n)
    (hr : b n = rightDigit) (hz : ∀ j < 4, a (j+n) = blank) :
    1 / (4 * scale n) ≤ raw a b := by
  have hp := scale_pos n
  have ha : a n = blank := by simpa using hz 0 (by norm_num)
  have hne : a n ≠ b n := by simpa [hr, ha, ne_comm] using rightDigit_ne
  have hpos : 0 < ‖code b - code a‖ := by linarith [geom_lower h hne]
  have hd2 : ‖code b - code a‖ ^ 2 ≤ (9/4) * scale n ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (geom_upper h).le 2
    unfold radius at hh
    linarith
  have hb : 3/4 ≤ coord (fun j => b (j+n)) 0 := by
    rw [coord_step]
    simp [hr, digit, rightDigit]
    exact div_nonneg (coord_bounds (fun k => b (k+1+n)) 0).1 (by norm_num)
  have hc : (2/3) * scale n ≤ code b 0 - code a 0 := by
    rw [coord_diff h, mul_comm (2/3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [small_coord a n hz 0]) hp.le
  unfold raw
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (1 / (4 * scale n)) * ((9/4) * scale n ^ 2) :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    _ = (9/16) * scale n := by field_simp; ring
    _ ≤ _ := by linarith

private noncomputable def transform (n : ℕ) (x : Plane) : ℝ := ∫ y, K n x y ∂cantor

private theorem transform_measurable (n : ℕ) : Measurable (transform n) :=
  (StronglyMeasurable.integral_prod_right' (ν := cantor) (measurable_K n).stronglyMeasurable).measurable

private theorem transform_jump (a : Address) (n : ℕ)
    (hz : ∀ j < 4, a (j+n) = blank) :
    1 / 32 ≤ transform (n+1) (code a) - transform n (code a) := by
  classical
  let P := {b | Pref a b n}
  let R := {b | Pref (Function.update a n rightDigit) b (n+1)}
  let u := 1 / (4 * scale n)
  let v := 1 / (64 * scale n)
  have hp := scale_pos n
  have hmP : MeasurableSet P := by rw [show P = _ from pref_cylinder a n]; exact measurable_cylinder _ _
  have hmR : MeasurableSet R := by
    rw [show R = _ from pref_cylinder (Function.update a n rightDigit) (n+1)]
    exact measurable_cylinder _ _
  have hd (k : ℕ) : transform k (code a) = ∫ b, K k (code a) (code b) ∂law := by
    unfold transform cantor
    exact integral_map measurable_code.aemeasurable (measurable_Kx k (code a)).aestronglyMeasurable
  have hi (k : ℕ) : Integrable (fun b => K k (code a) (code b)) law :=
    (integrable_const ((radius k)⁻¹)).mono'
      ((measurable_Kx k (code a)).comp measurable_code).aestronglyMeasurable
      (Eventually.of_forall fun b => norm_K k (code a) (code b))
  rw [hd, hd, ← integral_sub (hi _) (hi _)]
  have hle : (fun b => R.indicator (fun _ => u) b - P.indicator (fun _ => v) b) ≤
      fun b => K (n+1) (code a) (code b) - K n (code a) (code b) := by
    intro b
    have ha : a n = blank := by simpa using hz 0 (by norm_num)
    have hRP (h : b ∈ R) : Pref a b n := by
      intro k hk
      have he := h k (show k < n+1 by omega)
      simpa [Function.update_of_ne (by omega : k ≠ n)] using he
    have hRb (h : b ∈ R) : b n = rightDigit := by
      have he := h n (Nat.lt_succ_self n)
      simpa using he.symm
    change R.indicator (fun _ => u) b - P.indicator (fun _ => v) b ≤
      K (n+1) (code a) (code b) - K n (code a) (code b)
    rw [K_jump, jumpValue]
    by_cases hR : b ∈ R
    · have hP := hRP hR
      have hQ : ¬ Pref a b (n+1) := fun h =>
        rightDigit_ne ((hRb hR).symm.trans ((h n (Nat.lt_succ_self n)).symm.trans ha))
      rw [if_pos (show Pref a b n ∧ ¬ Pref a b (n+1) from ⟨hP, hQ⟩)]
      simp only [indicator_of_mem hR, indicator_of_mem (show b ∈ P from hP)]
      have := raw_right hP (hRb hR) hz
      have hv : 0 ≤ v := by dsimp [v]; positivity
      change u - v ≤ raw a b
      linarith
    · by_cases hP : b ∈ P
      · simp only [indicator_of_notMem hR, indicator_of_mem hP, zero_sub]
        by_cases hQ : Pref a b (n+1)
        · have hv : 0 ≤ v := by dsimp [v]; positivity
          simp [hQ, hv]
        · rw [if_pos (show Pref a b n ∧ ¬ Pref a b (n+1) from ⟨hP, hQ⟩)]
          exact raw_lower hP hQ hz
      · have hn : ¬ Pref a b n := hP
        simp [indicator_of_notMem hR, indicator_of_notMem hP, hn]
  have hli := integral_mono
    (((integrable_const u).indicator hmR).sub ((integrable_const v).indicator hmP))
    ((hi _).sub (hi _)) hle
  refine le_trans ?_ hli
  change 1 / 32 ≤ ∫ x, (R.indicator (fun _ => u) x - P.indicator (fun _ => v) x) ∂law
  rw [integral_sub ((integrable_const u).indicator hmR) ((integrable_const v).indicator hmP),
    integral_indicator_const _ hmR, integral_indicator_const _ hmP]
  have hm1 : law.real P = scale n := by
    rw [measureReal_def, law_pref, ENNReal.toReal_ofReal hp.le]
  have hm2 : law.real R = scale (n+1) := by
    rw [measureReal_def, law_pref, ENNReal.toReal_ofReal (scale_pos _).le]
  rw [hm1, hm2, scale_succ]
  simp only [smul_eq_mul, u, v]
  have hn : scale n ≠ 0 := hp.ne'
  field_simp
  nlinarith

/-- Independent disjoint blocks yield arbitrarily long runs in the same corner. -/
private theorem exists_run_ae (L : ℕ) :
    ∀ᵐ a ∂law, ∃ k : ℕ, ∀ i, k * L ≤ i → i < (k+1) * L → a i = blank := by
  classical
  let B (k : ℕ) := Finset.Ico (k * L) ((k+1) * L)
  let C (k : ℕ) := cylinder (B k) (fun _ => blank)
  have hB (k : ℕ) : (B k).card = L := by simp [B, Nat.card_Ico, Nat.add_mul]
  have hC (k : ℕ) : law (C k) = (1 / 4 : ℝ≥0∞) ^ L := by
    dsimp only [C]
    rw [law_cylinder, hB]
  have hCm (k : ℕ) : MeasurableSet (C k) := measurable_cylinder _ _
  have hBi : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    apply Pairwise.of_lt
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' : i < (a+1) * L := (Finset.mem_Ico.mp hi).2
    have hj' : b * L ≤ i := (Finset.mem_Ico.mp hj).1
    have hh : (a+1) * L ≤ b * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hab)
    exact (not_lt_of_ge (hh.trans hj')) hi'
  have hin : iIndepSet C law := by
    rw [iIndepSet_iff_meas_biInter hCm]
    intro s
    have he : (⋂ k ∈ s, C k) = cylinder (s.biUnion B) (fun _ => blank) := by
      ext a
      simp only [mem_iInter, C, mem_cylinder, Finset.mem_biUnion]
      constructor
      · rintro h i ⟨k, hk, hi⟩
        exact h k hk i hi
      · intro h k hk i hi
        exact h i ⟨k, hk, hi⟩
    rw [he, law_cylinder, Finset.card_biUnion (hBi.set_pairwise (↑s : Set ℕ))]
    simp [hC, hB, ← pow_mul, Nat.mul_comm]
  have hlim : law (limsup C atTop) = 1 :=
    measure_limsup_eq_one hCm hin (by
      simp_rw [hC]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _
        (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩)))
  have hu : law (⋃ k, C k) = 1 := by
    apply le_antisymm
    · simpa using (measure_mono (μ := law) (subset_univ (⋃ k, C k)))
    · rw [← hlim]
      exact measure_mono limsup_le_iSup
  have hae : ∀ᵐ a ∂law, a ∈ ⋃ k, C k :=
    (ae_iff_measure_eq (MeasurableSet.iUnion hCm).nullMeasurableSet).mpr
      (hu.trans measure_univ.symm)
  filter_upwards [hae] with a ha
  obtain ⟨k, hk⟩ := mem_iUnion.mp ha
  exact ⟨k, fun i hi hj => mem_cylinder.mp hk i (Finset.mem_Ico.mpr ⟨hi, hj⟩)⟩

private theorem transform_unbounded (M : ℝ) :
    ∀ᵐ x ∂cantor, ∃ n, M < ‖transform n x‖ := by
  unfold cantor
  apply (ae_map_iff measurable_code.aemeasurable ?_).mpr
  · obtain ⟨m, hm⟩ := exists_nat_gt (64 * M)
    filter_upwards [exists_run_ae (m+4)] with a ha
    obtain ⟨k, hk⟩ := ha
    let b := k * (m+4)
    have hinc (i : ℕ) (hi : i < m) :
        1/32 ≤ transform (b+i+1) (code a) - transform (b+i) (code a) := by
      apply transform_jump
      intro j hj
      apply hk
      · change b ≤ _
        omega
      · rw [Nat.add_mul, one_mul]
        change _ < b + (m+4)
        omega
    have htotal : (m : ℝ)/32 ≤ transform (b+m) (code a) - transform b (code a) := by
      have hadd (j : ℕ) (hj : j ≤ m) :
          (j : ℝ)/32 ≤ transform (b+j) (code a) - transform b (code a) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hh := hinc j (by omega)
          have hi := ih (by omega)
          push_cast
          rw [← Nat.add_assoc]
          linarith
      exact hadd m le_rfl
    by_contra! h
    have h1 := h (b+m)
    have h2 := h b
    rw [Real.norm_eq_abs] at h1 h2
    have h1' := (abs_le.mp h1).2
    have h2' := (abs_le.mp h2).1
    linarith
  · rw [show {x | ∃ n, M < ‖transform n x‖} =
      ⋃ n, {x | M < ‖transform n x‖} by ext x; simp]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (transform_measurable n).norm

private theorem boundary_cantor (n : ℕ) :
    ∀ᵐ x ∂cantor, ∀ᵐ y ∂cantor, ‖y - x‖ ≠ radius n := by
  have hm : MeasurableSet {p : Plane × Plane | ‖p.2 - p.1‖ = radius n} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have he (a : Address) : ∀ᵐ y ∂cantor, ‖y - code a‖ ≠ radius n :=
    (ae_map_iff measurable_code.aemeasurable ((measurableSet_eq_fun
      (by fun_prop) measurable_const).compl)).mpr
      (Eventually.of_forall fun b => boundary_avoided a b n)
  apply (ae_map_iff measurable_code.aemeasurable ?_).mpr (Eventually.of_forall he)
  simp only [ae_iff, not_ne_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := cantor) hm) measurable_const

private theorem contradict_main (h : type_of% @OMA.S_mo_484945.main) : False := by
  classical
  have hb (f : Density) : ∀ᵐ x ∂cantor, ∃ N : ℕ, ∀ n, ‖T f n x‖ ≤ N := by
    have he₀ : ∀ᵐ x ∂(Measure.hausdorffMeasure (1 : ℝ)),
        ∃ l, Tendsto (truncated (d := 1) 0 f x) (𝓝[>] 0) (𝓝 l) := by
      simpa using h 1 0 f (L1.integrable_coeFn f)
    have he := cantor_ac.ae_le he₀
    filter_upwards [he] with x hx
    obtain ⟨l, hl⟩ := hx
    have ht : Tendsto (fun n => T f n x) atTop (𝓝 l) := by
      simpa only [T, K, Function.comp_def, truncated_eq_integral] using hl.comp radius_tendsto
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
    obtain ⟨N, hN⟩ := exists_nat_gt C
    exact ⟨N, fun n => (hC _ (mem_range_self n)).trans hN.le⟩
  obtain ⟨ε, hε, B, hB⟩ := bounded_near_zero cantor T T_sub continuous_T measurable_T hb
  let c := ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let f (k : ℕ) : Density := c • densityOf (smooth cantor k)
  have hf (k : ℕ) : ‖f k‖ < ε := by
    simp [f, norm_smul, norm_densityOf _ (smooth_ac _ _), Real.norm_of_nonneg hc.le]
    dsimp [c]
    linarith
  let S (k : ℕ) := {x | ∀ n, ‖T (f k) n x‖ ≤ B}
  have hS (k : ℕ) : MeasurableSet (S k) := by
    rw [show S k = ⋂ n, {x | ‖T (f k) n x‖ ≤ B} by ext x; simp [S]]
    exact MeasurableSet.iInter fun n => measurableSet_le (measurable_T _ _).norm measurable_const
  let D (k : ℕ) := ⋃ j ≥ k, S j
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hS j
  have hDa : Antitone D := fun _ _ hij => iUnion₂_mono' fun j hj => ⟨j, hij.trans hj, rfl.subset⟩
  have hle : ENNReal.ofReal (1/2 : ℝ) ≤ cantor (⋂ k, D k) := by
    rw [hDa.measure_iInter (fun k => (hDm k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun k => (hB _ (hf k)).trans (measure_mono ?_)
    change S k ⊆ ⋃ j ≥ k, S j
    intro x hx
    exact mem_iUnion₂.mpr ⟨k, le_rfl, hx⟩
  have hzero : cantor (⋂ k, D k) = 0 := by
    have he : ∀ᵐ x ∂cantor, ¬ x ∈ ⋂ k, D k := by
      filter_upwards [transform_unbounded (B / c), ae_all_iff.mpr boundary_cantor] with x hx hboundary
      obtain ⟨n, hn⟩ := hx
      have hp : B < ‖c * transform n x‖ := by
        rw [norm_mul, Real.norm_of_nonneg hc.le]
        exact (div_lt_iff₀ hc).mp hn |>.trans_eq (mul_comm _ _)
      have ht : Tendsto (fun k => T (f k) n x) atTop (𝓝 (c * transform n x)) := by
        simp only [f, T_smul, T_densityOf _ (smooth_ac _ _), transform]
        exact (smooth_limit cantor n x (hboundary n)).const_mul c
      obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.norm.eventually (eventually_gt_nhds hp))
      intro hx'
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx' k)
      exact not_lt_of_ge (hjx n) (hk j hj)
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp he)
  rw [hzero] at hle
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) hle

end OMA.MO484945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484945.main) :=
  OMA.MO484945.contradict_main
