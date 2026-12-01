import OMAStatements.S_mo_87983
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set TopologicalSpace CompactlySupported CompactlySupportedContinuousMap
open scoped BoundedContinuousFunction

namespace Mo87983Proof

/-- Halving/shrinking lemma for finite atomless measures: every measurable set of positive
measure contains a measurable subset of arbitrarily small positive measure. -/
private theorem exists_measurable_pos_lt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h_atomless : ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s) :
    ∀ k : ℕ, ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ (2 : ENNReal) ^ k * μ t ≤ μ s := by
  intro k
  induction k with
  | zero =>
    intro s hs hpos
    exact ⟨s, hs, Subset.rfl, hpos, by simp⟩
  | succ k ih =>
    intro s hs hpos
    obtain ⟨t, ht_m, ht_sub, ht_pos, ht_le⟩ := ih s hs hpos
    obtain ⟨t', ht'_m, ht'_sub, ht'_pos, ht'_lt⟩ := h_atomless t ht_m ht_pos
    have h_diff_m : MeasurableSet (t \ t') := ht_m.diff ht'_m
    have h_sum : μ t' + μ (t \ t') = μ t := by
      rw [← measure_union disjoint_sdiff_self_right h_diff_m]
      simp [Set.union_sdiff_cancel ht'_sub]
    have h_diff_pos : 0 < μ (t \ t') := by
      by_contra h0
      have hz : μ (t \ t') = 0 := le_antisymm (not_lt.mp h0) bot_le
      rw [hz, add_zero] at h_sum
      exact ht'_lt.ne h_sum
    by_cases h_cmp : μ t' ≤ μ (t \ t')
    · refine ⟨t', ht'_m, ht'_sub.trans ht_sub, ht'_pos, ?_⟩
      calc (2 : ENNReal) ^ (k + 1) * μ t'
          = (2 : ENNReal) ^ k * (2 * μ t') := by rw [pow_succ, mul_assoc]
        _ ≤ (2 : ENNReal) ^ k * μ t := by
            refine mul_le_mul le_rfl ?_ bot_le bot_le
            rw [two_mul, ← h_sum]
            exact add_le_add le_rfl h_cmp
        _ ≤ μ s := ht_le
    · have h_cmp' : μ (t \ t') ≤ μ t' := (not_le.mp h_cmp).le
      refine ⟨t \ t', h_diff_m, Set.sdiff_subset.trans ht_sub, h_diff_pos, ?_⟩
      calc (2 : ENNReal) ^ (k + 1) * μ (t \ t')
          = (2 : ENNReal) ^ k * (2 * μ (t \ t')) := by rw [pow_succ, mul_assoc]
        _ ≤ (2 : ENNReal) ^ k * μ t := by
            refine mul_le_mul le_rfl ?_ bot_le bot_le
            rw [two_mul, ← h_sum]
            exact add_le_add h_cmp' le_rfl
        _ ≤ μ s := ht_le

private theorem exists_measurable_pos_lt_eps
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h_atomless : ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    {s : Set X} (hs : MeasurableSet s) (hpos : 0 < μ s) {ε : ENNReal} (hε : 0 < ε) :
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < ε := by
  by_cases hε_top : ε = ⊤
  · subst hε_top
    exact ⟨s, hs, Subset.rfl, hpos, measure_lt_top μ s⟩
  · have h_tend : Tendsto (fun k : ℕ => ((1 / 2 : ENNReal) ^ k) * μ s) atTop (nhds 0) := by
      have h_pow : Tendsto (fun k : ℕ => (1 / 2 : ENNReal) ^ k) atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      simpa using ENNReal.Tendsto.mul_const h_pow (Or.inr (measure_ne_top μ s))
    have h_ev : ∀ᶠ k : ℕ in atTop, ((1 / 2 : ENNReal) ^ k) * μ s < ε :=
      h_tend (Iio_mem_nhds hε)
    obtain ⟨k, hk⟩ := h_ev.exists
    obtain ⟨t, ht_m, ht_sub, ht_pos, ht_le⟩ := exists_measurable_pos_lt μ h_atomless k s hs hpos
    refine ⟨t, ht_m, ht_sub, ht_pos, lt_of_le_of_lt ?_ hk⟩
    have h_inv : (1 / 2 : ENNReal) ^ k * (2 : ENNReal) ^ k = 1 := by
      rw [← mul_pow, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow]
    calc μ t = ((1 / 2 : ENNReal) ^ k * (2 : ENNReal) ^ k) * μ t := by rw [h_inv, one_mul]
      _ = (1 / 2 : ENNReal) ^ k * ((2 : ENNReal) ^ k * μ t) := by rw [mul_assoc]
      _ ≤ (1 / 2 : ENNReal) ^ k * μ s := mul_le_mul le_rfl ht_le bot_le bot_le

private structure CompactSplit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (C : Set X) (ε : ENNReal) where
  c0 : Set X
  c1 : Set X
  compact0 : IsCompact c0
  compact1 : IsCompact c1
  sub0 : c0 ⊆ C
  sub1 : c1 ⊆ C
  disj : Disjoint c0 c1
  pos0 : 0 < μ c0
  lt0 : μ c0 < ε
  pos1 : 0 < μ c1
  lt1 : μ c1 < ε

/-- Splitting a compact positive-measure set into two disjoint compact positive-measure subsets
each of measure strictly below `ε`. -/
private noncomputable def splitCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (h_atomless : ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    {C : Set X} (hC : IsCompact C) (hC_pos : 0 < μ C) {ε : ENNReal} (hε : 0 < ε) :
    CompactSplit μ C ε := by
  have h_ex : ∃ C₀ C₁ : Set X, IsCompact C₀ ∧ IsCompact C₁ ∧
      C₀ ⊆ C ∧ C₁ ⊆ C ∧ Disjoint C₀ C₁ ∧
      0 < μ C₀ ∧ μ C₀ < ε ∧ 0 < μ C₁ ∧ μ C₁ < ε := by
    have hC_m : MeasurableSet C := hC.isClosed.measurableSet
    obtain ⟨T, hT_m, hT_sub, hT_pos, hT_lt⟩ := h_atomless C hC_m hC_pos
    have hD_m : MeasurableSet (C \ T) := hC_m.diff hT_m
    have h_sum : μ T + μ (C \ T) = μ C := by
      rw [← measure_union disjoint_sdiff_self_right hD_m]
      simp [Set.union_sdiff_cancel hT_sub]
    have hD_pos : 0 < μ (C \ T) := by
      by_contra h0
      have hz : μ (C \ T) = 0 := le_antisymm (not_lt.mp h0) bot_le
      rw [hz, add_zero] at h_sum
      exact hT_lt.ne h_sum
    obtain ⟨T₀, hT₀_m, hT₀_sub, hT₀_pos, hT₀_lt⟩ :=
      exists_measurable_pos_lt_eps μ h_atomless hT_m hT_pos hε
    obtain ⟨T₁, hT₁_m, hT₁_sub, hT₁_pos, hT₁_lt⟩ :=
      exists_measurable_pos_lt_eps μ h_atomless hD_m hD_pos hε
    obtain ⟨C₀, hC₀_sub, hC₀_comp, hC₀_pos⟩ := Measure.InnerRegular.innerRegular hT₀_m 0 hT₀_pos
    obtain ⟨C₁, hC₁_sub, hC₁_comp, hC₁_pos⟩ := Measure.InnerRegular.innerRegular hT₁_m 0 hT₁_pos
    exact ⟨C₀, C₁, hC₀_comp, hC₁_comp,
      hC₀_sub.trans (hT₀_sub.trans hT_sub),
      hC₁_sub.trans (hT₁_sub.trans Set.sdiff_subset),
      Set.disjoint_of_subset (hC₀_sub.trans hT₀_sub) (hC₁_sub.trans hT₁_sub)
        disjoint_sdiff_self_right,
      hC₀_pos, (measure_mono hC₀_sub).trans_lt hT₀_lt,
      hC₁_pos, (measure_mono hC₁_sub).trans_lt hT₁_lt⟩
  let C₀ := Classical.choose h_ex
  let h₁ := Classical.choose_spec h_ex
  let C₁ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  exact
    { c0 := C₀
      c1 := C₁
      compact0 := h₂.1
      compact1 := h₂.2.1
      sub0 := h₂.2.2.1
      sub1 := h₂.2.2.2.1
      disj := h₂.2.2.2.2.1
      pos0 := h₂.2.2.2.2.2.1
      lt0 := h₂.2.2.2.2.2.2.1
      pos1 := h₂.2.2.2.2.2.2.2.1
      lt1 := h₂.2.2.2.2.2.2.2.2 }

/-- Binary expansion map from `ℕ → Bool` to `Set.Icc (0 : ℝ) 1`. -/
private noncomputable def binVal (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if b n then (1 : ℝ) / 2 / 2 ^ n else 0

private theorem binVal_mem_Icc (b : ℕ → Bool) : binVal b ∈ Set.Icc (0 : ℝ) 1 := by
  have h_sum : Summable (fun n : ℕ => (1 : ℝ) / 2 / 2 ^ n) := summable_geometric_two' 1
  have h_b_sum : Summable (fun n : ℕ => if b n then (1 : ℝ) / 2 / 2 ^ n else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h_sum
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨tsum_nonneg fun n => by split_ifs <;> positivity, ?_⟩
  calc binVal b
      ≤ ∑' n : ℕ, (1 : ℝ) / 2 / 2 ^ n := by
        refine h_b_sum.tsum_le_tsum (fun n => ?_) h_sum
        split_ifs
        · exact le_rfl
        · positivity
    _ = 1 := tsum_geometric_two' 1

private noncomputable def binMap (b : ℕ → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨binVal b, binVal_mem_Icc b⟩

private theorem continuous_binMap : Continuous binMap := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_tsum ?_ (summable_geometric_two' 1) fun n b => ?_
  · intro n
    have : Continuous (fun x : Bool => if x then (1 : ℝ) / 2 / 2 ^ n else 0) :=
      continuous_of_discreteTopology
    exact this.comp (continuous_apply n)
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp; positivity

private noncomputable def binStep (r : ℝ) : ℝ × Bool :=
  if 1 / 2 ≤ r then (2 * r - 1, true) else (2 * r, false)

private noncomputable def binSeq (x : ℝ) : ℕ → ℝ × Bool
  | 0 => binStep x
  | n + 1 => binStep (binSeq x n).1

private theorem surjective_binMap : Function.Surjective binMap := by
  rintro ⟨x, hx0, hx1⟩
  let r : ℕ → ℝ
    | 0 => x
    | n + 1 => (binSeq x n).1
  let b : ℕ → Bool := fun n => (binSeq x n).2
  have hr_mem : ∀ n, r n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx1⟩
    | succ n ih =>
      have h_eq : r (n + 1) = (binStep (r n)).1 := by
        cases n with
        | zero => rfl
        | succ n => rfl
      rw [h_eq]
      dsimp only [binStep]
      split_ifs <;> constructor <;> linarith [ih.1, ih.2]
  have hr_eq : ∀ n, r n = (if b n then (1 : ℝ) / 2 else 0) + (1 / 2) * r (n + 1) := by
    intro n
    have h_step : binSeq x n = binStep (r n) := by
      cases n with
      | zero => rfl
      | succ n => rfl
    have hb_eq : b n = (binStep (r n)).2 := by
      change (binSeq x n).2 = _
      rw [h_step]
    have hr1_eq : r (n + 1) = (binStep (r n)).1 := by
      change (binSeq x n).1 = _
      rw [h_step]
    rw [hb_eq, hr1_eq]
    by_cases h : (1 / 2 : ℝ) ≤ r n
    · simp only [binStep, if_pos h, ↓reduceIte]; ring
    · simp only [binStep, if_neg h, Bool.false_eq_true, ↓reduceIte]; ring
  have h_part : ∀ N : ℕ,
      x = (∑ n ∈ Finset.range N, if b n then (1 : ℝ) / 2 / 2 ^ n else 0) + (1 / 2 : ℝ) ^ N * r N := by
    intro N
    induction N with
    | zero => simp [r]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h_step := hr_eq N
      calc x = (∑ n ∈ Finset.range N, if b n then (1 : ℝ) / 2 / 2 ^ n else 0) +
              (1 / 2 : ℝ) ^ N * ((if b N then (1 : ℝ) / 2 else 0) + (1 / 2) * r (N + 1)) := by
            conv_lhs => rw [ih]
            rw [← h_step]
        _ = (∑ n ∈ Finset.range N, if b n then (1 : ℝ) / 2 / 2 ^ n else 0) +
              (if b N then (1 : ℝ) / 2 / 2 ^ N else 0) + (1 / 2 : ℝ) ^ (N + 1) * r (N + 1) := by
            cases hbn : b N <;> simp <;> ring
  have h_hasSum : HasSum (fun n : ℕ => if b n then (1 : ℝ) / 2 / 2 ^ n else 0) x := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by split_ifs <;> positivity)]
    have h_rem : Tendsto (fun N : ℕ => x - (1 / 2 : ℝ) ^ N * r N) atTop (nhds x) := by
      have h_zero : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * r N) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
          (fun N => mul_nonneg (by positivity) (hr_mem N).1)
          (fun N => ?_)
        simpa using mul_le_mul_of_nonneg_left (hr_mem N).2 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ N)
      simpa using tendsto_const_nhds.sub h_zero
    refine h_rem.congr fun N => ?_
    linarith [h_part N]
  exact ⟨b, Subtype.ext h_hasSum.tsum_eq⟩

/-- Non-Lebesgue-measurable Vitali subset of `Set.Icc (0 : ℝ) 1`. -/
private theorem exists_not_nullMeasurable_vitali :
    ∃ V : Set (Set.Icc (0 : ℝ) 1),
      ¬ NullMeasurableSet (Subtype.val '' V) (volume : Measure ℝ) := by
  let r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop :=
    fun x y => ∃ q : ℚ, (x : ℝ) - (y : ℝ) = q
  let s : Setoid (Set.Icc (0 : ℝ) 1) :=
    { r := r
      iseqv :=
        { refl := fun _ => ⟨0, by simp⟩
          symm := fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩
          trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₁ + q₂, by push_cast; linarith⟩ } }
  let V : Set (Set.Icc (0 : ℝ) 1) := Set.range (@Quotient.out _ s)
  refine ⟨V, fun hV => ?_⟩
  let W : Set ℝ := Subtype.val '' V
  have hW_null : NullMeasurableSet W volume := hV
  have h_disj : ∀ q₁ q₂ : ℚ, q₁ ≠ q₂ →
      Disjoint ((fun z => z + (q₁ : ℝ)) '' W) ((fun z => z + (q₂ : ℝ)) '' W) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨x₁, ⟨c₁, rfl⟩, rfl⟩, h₁⟩⟩ ⟨_, ⟨⟨x₂, ⟨c₂, rfl⟩, rfl⟩, h₂⟩⟩
    have h_eq_r : ((@Quotient.out (Set.Icc (0 : ℝ) 1) s c₁ : Set.Icc (0 : ℝ) 1) : ℝ) -
        ((@Quotient.out (Set.Icc (0 : ℝ) 1) s c₂ : Set.Icc (0 : ℝ) 1) : ℝ) = ((q₂ - q₁ : ℚ) : ℝ) := by
      push_cast
      linarith
    have h_rel : s.r (Quotient.out c₁) (Quotient.out c₂) := ⟨q₂ - q₁, h_eq_r⟩
    have hc : c₁ = c₂ := by
      calc c₁ = Quotient.mk s (Quotient.out c₁) := (Quotient.out_eq c₁).symm
        _ = Quotient.mk s (Quotient.out c₂) := Quotient.sound h_rel
        _ = c₂ := Quotient.out_eq c₂
    subst hc
    apply hne
    exact_mod_cast (by linarith : (q₁ : ℝ) = (q₂ : ℝ))
  have h_vol_trans : ∀ q : ℚ,
      volume ((fun z => z + (q : ℝ)) '' W) = volume W := by
    intro q
    simp [Set.image_add_right]
  have hW_zero : volume W = 0 := by
    let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
    let T : ℕ → Set ℝ := fun n => (fun z => z + f n) '' W
    have hT_m : ∀ n, NullMeasurableSet (T n) volume := fun n => by
      have : T n = (fun z => z + (-f n)) ⁻¹' W := by
        ext y
        simp only [T, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨y + (-f n), hy, by ring⟩
      rw [this]
      exact hW_null.preimage (measurePreserving_add_right volume (-f n)).quasiMeasurePreserving
    have hT_disj : Pairwise fun m n => Disjoint (T m) (T n) := by
      intro m n hmn
      have hq : ((1 : ℚ) / (m + 1 : ℕ)) ≠ ((1 : ℚ) / (n + 1 : ℕ)) := by
        intro heq
        have h_mn : (m : ℚ) + 1 = (n : ℚ) + 1 := by
          have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp at heq
          push_cast at heq
          exact heq.symm
        have hm_nat : m = n := by exact_mod_cast (by linarith : (m : ℚ) = (n : ℚ))
        exact hmn hm_nat
      simpa [T, f] using h_disj ((1 : ℚ) / (m + 1 : ℕ)) ((1 : ℚ) / (n + 1 : ℕ)) hq
    have hT_sub : (⋃ n : ℕ, T n) ⊆ Set.Icc (0 : ℝ) 2 := by
      refine Set.iUnion_subset fun n y hy => ?_
      rcases hy with ⟨z, ⟨⟨x, _, rfl⟩, rfl⟩⟩
      have hx0 := x.2.1
      have hx1 := x.2.2
      have hf0 : 0 ≤ f n := by dsimp [f]; positivity
      have hf1 : f n ≤ 1 := by
        dsimp [f]
        rw [div_le_one (by positivity)]
        linarith
      exact ⟨by linarith, by linarith⟩
    have h_sum_le : (∑' n : ℕ, volume (T n)) ≤ volume (Set.Icc (0 : ℝ) 2) := by
      rw [← measure_iUnion₀ (fun m n hmn => (hT_disj hmn).aedisjoint) hT_m]
      exact measure_mono hT_sub
    have h_each : ∀ n : ℕ, volume (T n) = volume W := fun n => by
      simp [T, f]
    simp_rw [h_each] at h_sum_le
    have h_fin : volume (Set.Icc (0 : ℝ) 2) = 2 := by
      rw [Real.volume_Icc]
      norm_num
    rw [h_fin] at h_sum_le
    by_contra h_ne
    have h_inf : (∑' _ : ℕ, volume W) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero h_ne
    rw [h_inf] at h_sum_le
    exact absurd h_sum_le (by simp)
  have h_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (fun z => z + (q : ℝ)) '' W := by
    intro x hx
    let y : Set.Icc (0 : ℝ) 1 := @Quotient.out _ s (Quotient.mk s ⟨x, hx⟩)
    have hy_eq : s.r ⟨x, hx⟩ y := Quotient.exact (@Quotient.out_eq _ s (Quotient.mk s ⟨x, hx⟩)).symm
    rcases hy_eq with ⟨q, hq⟩
    refine Set.mem_iUnion.mpr ⟨q, (y : ℝ), ⟨y, ⟨Quotient.mk s ⟨x, hx⟩, rfl⟩, rfl⟩, ?_⟩
    linarith
  have h_le_zero : volume (Set.Icc (0 : ℝ) 1) ≤ 0 := by
    calc volume (Set.Icc (0 : ℝ) 1)
        ≤ volume (⋃ q : ℚ, (fun z => z + (q : ℝ)) '' W) := measure_mono h_cov
      _ ≤ ∑' q : ℚ, volume ((fun z => z + (q : ℝ)) '' W) := measure_iUnion_le _
      _ = ∑' _ : ℚ, 0 := by simp [hW_zero]
      _ = 0 := by simp
  have h_one : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  rw [h_one] at h_le_zero
  exact absurd h_le_zero (by norm_num)

private noncomputable def treeBuild
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (h_atom : ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    (h_univ_pos : 0 < μ Set.univ) :
    (n : ℕ) → {f : (Fin n → Bool) → Set X //
      (∀ w, IsCompact (f w)) ∧
      (∀ w, 0 < μ (f w)) ∧
      (n = 0 ∨ ∀ w, μ (f w) < (1 / 4 : ENNReal) ^ n) ∧
      (Pairwise fun w₁ w₂ => Disjoint (f w₁) (f w₂))}
  | 0 => ⟨fun _ => Set.univ, fun _ => isCompact_univ, fun _ => h_univ_pos,
      Or.inl rfl, fun w₁ w₂ hne => absurd (Subsingleton.elim w₁ w₂) hne⟩
  | n + 1 =>
    let prev := treeBuild μ h_atom h_univ_pos n
    let splitAt (u : Fin n → Bool) :=
      splitCompact μ h_atom (C := prev.1 u) (prev.2.1 u) (prev.2.2.1 u)
        (ε := (1 / 4 : ENNReal) ^ (n + 1))
        (ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by simp)) _)
    let f : (Fin (n + 1) → Bool) → Set X := fun w =>
      let c := splitAt (Fin.init w)
      if w (Fin.last n) then c.c1 else c.c0
    ⟨f,
      fun w => by
        dsimp only [f]
        split_ifs
        · exact (splitAt (Fin.init w)).compact1
        · exact (splitAt (Fin.init w)).compact0,
      fun w => by
        dsimp only [f]
        split_ifs
        · exact (splitAt (Fin.init w)).pos1
        · exact (splitAt (Fin.init w)).pos0,
      Or.inr fun w => by
        dsimp only [f]
        split_ifs
        · exact (splitAt (Fin.init w)).lt1
        · exact (splitAt (Fin.init w)).lt0,
      fun w₁ w₂ hne => by
        dsimp only [f]
        by_cases h_init : Fin.init w₁ = Fin.init w₂
        · have h_last : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := by
            intro hl
            apply hne
            ext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · exact congrFun h_init j
            · exact hl
          rw [h_init]
          have hd := (splitAt (Fin.init w₂)).disj
          cases hb₁ : w₁ (Fin.last n) <;> cases hb₂ : w₂ (Fin.last n)
          · exact absurd (hb₁.trans hb₂.symm) h_last
          · simp [hd]
          · simp [hd.symm]
          · exact absurd (hb₁.trans hb₂.symm) h_last
        · have h_prev := prev.2.2.2.2 h_init
          have hs₁ : (if w₁ (Fin.last n) then (splitAt (Fin.init w₁)).c1
              else (splitAt (Fin.init w₁)).c0) ⊆ prev.1 (Fin.init w₁) := by
            split_ifs
            · exact (splitAt (Fin.init w₁)).sub1
            · exact (splitAt (Fin.init w₁)).sub0
          have hs₂ : (if w₂ (Fin.last n) then (splitAt (Fin.init w₂)).c1
              else (splitAt (Fin.init w₂)).c0) ⊆ prev.1 (Fin.init w₂) := by
            split_ifs
            · exact (splitAt (Fin.init w₂)).sub1
            · exact (splitAt (Fin.init w₂)).sub0
          exact Set.disjoint_of_subset hs₁ hs₂ h_prev⟩

private theorem treeBuild_sub_init
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (h_atom : ∀ s : Set X, MeasurableSet s → 0 < μ s →
      ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    (h_univ_pos : 0 < μ Set.univ)
    (n : ℕ) (w : Fin (n + 1) → Bool) :
    (treeBuild μ h_atom h_univ_pos (n + 1)).1 w ⊆
      (treeBuild μ h_atom h_univ_pos n).1 (Fin.init w) := by
  dsimp only [treeBuild]
  split_ifs
  · exact CompactSplit.sub1 _
  · exact CompactSplit.sub0 _

end Mo87983Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87983.main) := by
  rintro ⟨X, _, _, _, _, _, μ, h_fin, h_ne, h_atom, _, h_inner, h_comp⟩
  have h_univ_pos : 0 < μ Set.univ := zero_lt_iff.mpr (Measure.measure_univ_ne_zero.mpr h_ne)
  let build := Mo87983Proof.treeBuild μ h_atom h_univ_pos
  have h_sub_init : ∀ n (w : Fin (n + 1) → Bool), (build (n + 1)).1 w ⊆ (build n).1 (Fin.init w) :=
    Mo87983Proof.treeBuild_sub_init μ h_atom h_univ_pos
  let K : Set X := ⋂ n : ℕ, ⋃ w : Fin n → Bool, (build n).1 w
  have hK_closed : IsClosed K :=
    isClosed_iInter fun n => isClosed_iUnion_of_finite fun w => (build n).2.1 w |>.isClosed
  have hK_comp : IsCompact K := hK_closed.isCompact
  have hK_zero : μ K = 0 := by
    have h_le : ∀ n : ℕ, μ K ≤ (1 / 2 : ENNReal) ^ (n + 1) := by
      intro n
      have h_sub : K ⊆ ⋃ w : Fin (n + 1) → Bool, (build (n + 1)).1 w := Set.iInter_subset _ (n + 1)
      have h_lt := ((build (n + 1)).2.2.2.1).resolve_left (Nat.succ_ne_zero n)
      calc μ K ≤ μ (⋃ w : Fin (n + 1) → Bool, (build (n + 1)).1 w) := measure_mono h_sub
        _ ≤ ∑ w : Fin (n + 1) → Bool, μ ((build (n + 1)).1 w) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ : Fin (n + 1) → Bool, (1 / 4 : ENNReal) ^ (n + 1) :=
            Finset.sum_le_sum fun w _ => (h_lt w).le
        _ = (2 : ENNReal) ^ (n + 1) * (1 / 4 : ENNReal) ^ (n + 1) := by
            simp [Finset.card_univ, Fintype.card_bool]
        _ = (1 / 2 : ENNReal) ^ (n + 1) := by
            rw [← mul_pow]
            have h_half : (2 : ENNReal) * (1 / 4 : ENNReal) = 1 / 2 := by
              rw [show (4 : ENNReal) = 2 * 2 by norm_num, one_div,
                ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
                ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]
            rw [h_half]
    have h_tend : Tendsto (fun n : ℕ => (1 / 2 : ENNReal) ^ (n + 1)) atTop (nhds 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact le_antisymm (ge_of_tendsto h_tend (Eventually.of_forall h_le)) bot_le
  let Btrue (n : ℕ) : Set X := ⋃ w : {w : Fin (n + 1) → Bool // w (Fin.last n) = true},
    (build (n + 1)).1 w.1
  let Bfalse (n : ℕ) : Set X := ⋃ w : {w : Fin (n + 1) → Bool // w (Fin.last n) = false},
    (build (n + 1)).1 w.1
  have hBtrue_closed : ∀ n, IsClosed (Btrue n) := fun n =>
    isClosed_iUnion_of_finite fun w => ((build (n + 1)).2.1 w.1).isClosed
  have hBfalse_closed : ∀ n, IsClosed (Bfalse n) := fun n =>
    isClosed_iUnion_of_finite fun w => ((build (n + 1)).2.1 w.1).isClosed
  have hB_disj : ∀ n, Disjoint (Btrue n) (Bfalse n) := by
    intro n
    rw [Set.disjoint_left]
    rintro x hx1 hx2
    rcases Set.mem_iUnion.mp hx1 with ⟨w₁, hw₁⟩
    rcases Set.mem_iUnion.mp hx2 with ⟨w₂, hw₂⟩
    have hne : w₁.1 ≠ w₂.1 := by
      intro h_eq
      have h1 := w₁.2
      have h2 := w₂.2
      rw [h_eq, h2] at h1
      exact Bool.false_ne_true h1
    exact Set.disjoint_left.mp ((build (n + 1)).2.2.2.2 hne) hw₁ hw₂
  have hB_cov : ∀ n, K ⊆ Btrue n ∪ Bfalse n := by
    intro n x hx
    have hx' : x ∈ ⋃ w : Fin (n + 1) → Bool, (build (n + 1)).1 w :=
      Set.iInter_subset _ (n + 1) hx
    rcases Set.mem_iUnion.mp hx' with ⟨w, hw⟩
    cases hb : w (Fin.last n)
    · right
      exact Set.mem_iUnion.mpr ⟨⟨w, hb⟩, hw⟩
    · left
      exact Set.mem_iUnion.mpr ⟨⟨w, hb⟩, hw⟩
  classical
  let f_map : K → (ℕ → Bool) := fun x n => decide (x.1 ∈ Btrue n)
  have hf_cont : Continuous f_map := by
    refine continuous_pi fun n => ?_
    rw [continuous_iff_isClosed]
    intro s _
    have h_pre_true : (fun x : K => f_map x n) ⁻¹' {true} = Subtype.val ⁻¹' Btrue n := by
      ext x
      simp [f_map]
    have h_pre_false : (fun x : K => f_map x n) ⁻¹' {false} = Subtype.val ⁻¹' Bfalse n := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f_map, decide_eq_false_iff_not]
      constructor
      · intro hnot
        rcases hB_cov n x.2 with ht | hf
        · exact absurd ht hnot
        · exact hf
      · intro hf ht
        exact Set.disjoint_left.mp (hB_disj n) ht hf
    have h_eq_s : (fun x : K => f_map x n) ⁻¹' s =
        (if true ∈ s then Subtype.val ⁻¹' Btrue n else ∅) ∪
        (if false ∈ s then Subtype.val ⁻¹' Bfalse n else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union]
      cases hfx : f_map x n
      · have hx : x ∈ Subtype.val ⁻¹' Bfalse n := by
          rw [← h_pre_false]
          exact hfx
        have hnot : x ∉ Subtype.val ⁻¹' Btrue n := by
          rw [← h_pre_true]
          simp [hfx]
        split_ifs <;> simp_all
      · have hx : x ∈ Subtype.val ⁻¹' Btrue n := by
          rw [← h_pre_true]
          exact hfx
        have hnot : x ∉ Subtype.val ⁻¹' Bfalse n := by
          rw [← h_pre_false]
          simp [hfx]
        split_ifs <;> simp_all
    rw [h_eq_s]
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact (hBtrue_closed n).preimage continuous_subtype_val
      · exact isClosed_empty
    · split_ifs
      · exact (hBfalse_closed n).preimage continuous_subtype_val
      · exact isClosed_empty
  have hf_surj : Function.Surjective f_map := by
    intro b
    let S : ℕ → Set X := fun n => (build n).1 (fun i => b i.1)
    have hS_ne : ∀ n, (S n).Nonempty := fun n => by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have h0 : μ (S n) = 0 := by simp [h_empty]
      exact ((build n).2.2.1 _).ne' h0
    have hS_anti : Antitone S := by
      refine antitone_nat_of_succ_le fun n => ?_
      have h_sub := h_sub_init n (fun i : Fin (n + 1) => b i.1)
      have h_init : Fin.init (fun i : Fin (n + 1) => b i.1) = fun i : Fin n => b i.1 := by
        ext i; rfl
      simpa [S, h_init] using h_sub
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun n => hS_anti (Nat.le_succ n)) hS_ne ((build 0).2.1 _)
      (fun n => ((build n).2.1 _).isClosed)
    have hxK : x ∈ K := Set.mem_iInter.mpr fun n =>
      Set.mem_iUnion.mpr ⟨fun i => b i.1, Set.mem_iInter.mp hx n⟩
    refine ⟨⟨x, hxK⟩, funext fun n => ?_⟩
    have hx_n : x ∈ (build (n + 1)).1 (fun i : Fin (n + 1) => b i.1) := Set.mem_iInter.mp hx (n + 1)
    cases hbn : b n
    · have hx_f : x ∈ Bfalse n := Set.mem_iUnion.mpr ⟨⟨fun i => b i.1, by simp [hbn]⟩, hx_n⟩
      have hx_nt : x ∉ Btrue n := fun ht => Set.disjoint_left.mp (hB_disj n) ht hx_f
      simp [f_map, hx_nt]
    · have hx_t : x ∈ Btrue n := Set.mem_iUnion.mpr ⟨⟨fun i => b i.1, by simp [hbn]⟩, hx_n⟩
      simp [f_map, hx_t]
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := let ⟨x, _⟩ := hf_surj (fun _ => false); ⟨x⟩
  let I := Set.Icc (0 : ℝ) 1
  let g : C(K, I) := ⟨Mo87983Proof.binMap ∘ f_map, Mo87983Proof.continuous_binMap.comp hf_cont⟩
  have hg_surj : Function.Surjective g := Mo87983Proof.surjective_binMap.comp hf_surj
  -- Lebesgue measure restricted to `I = [0, 1]`.
  let ν : Measure I := (volume : Measure ℝ).comap (Subtype.val : I → ℝ)
  have hI_emb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  have hν_univ : ν Set.univ = 1 := by
    rw [hI_emb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1) = 1
    rw [Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; simp⟩
  -- Hahn-Banach extension of integration wrt `ν` from `C(I, ℝ)` to `C(K, ℝ)`.
  let Φ_map : (I →ᵇ ℝ) →ₗ[ℝ] (K →ᵇ ℝ) :=
    { toFun := fun φ => φ.compContinuous g
      map_add' := fun φ₁ φ₂ => by ext x; rfl
      map_smul' := fun c φ => by ext x; rfl }
  have hΦ_inj : Function.Injective Φ_map := by
    intro φ₁ φ₂ h
    ext y
    obtain ⟨x, rfl⟩ := hg_surj y
    exact congrArg (fun ψ : K →ᵇ ℝ => ψ x) h
  have h_int : ∀ φ : I →ᵇ ℝ, Integrable φ ν := fun φ =>
    Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun y => φ.norm_coe_le_norm y)
  let L₀_lin : (I →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ y : I, φ y ∂ν
      map_add' := fun φ₁ φ₂ => integral_add (h_int φ₁) (h_int φ₂)
      map_smul' := fun c φ => integral_smul c φ }
  have hL₀_bound : ∀ φ : I →ᵇ ℝ, L₀_lin φ ≤ ‖Φ_map φ‖ := by
    intro φ
    have h_norm : ‖Φ_map φ‖ = ‖φ‖ := by
      apply le_antisymm
      · rw [BoundedContinuousFunction.norm_le (norm_nonneg φ)]
        intro x; exact φ.norm_coe_le_norm (g x)
      · rw [BoundedContinuousFunction.norm_le (norm_nonneg (Φ_map φ))]
        intro y; obtain ⟨x, rfl⟩ := hg_surj y; exact (Φ_map φ).norm_coe_le_norm x
    rw [h_norm]
    calc ∫ y : I, φ y ∂ν ≤ |∫ y : I, φ y ∂ν| := le_abs_self _
      _ ≤ ∫ y : I, |φ y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ : I, ‖φ‖ ∂ν :=
          integral_mono (h_int φ).abs (integrable_const ‖φ‖) fun y => φ.norm_coe_le_norm y
      _ = ‖φ‖ := by simp [measureReal_def, hν_univ]
  let p : Submodule ℝ (K →ᵇ ℝ) := LinearMap.range Φ_map
  let e : (I →ᵇ ℝ) ≃ₗ[ℝ] p := LinearEquiv.ofInjective Φ_map hΦ_inj
  let f_pmap : (K →ᵇ ℝ) →ₗ.[ℝ] ℝ :=
    { domain := p
      toFun := L₀_lin.comp e.symm.toLinearMap }
  obtain ⟨Λ, hΛ_ext, hΛ_bound⟩ := exists_extension_of_le_sublinear f_pmap (fun ψ => ‖ψ‖)
    (fun c hc ψ => by rw [norm_smul, Real.norm_of_nonneg hc.le])
    (fun ψ₁ ψ₂ => norm_add_le ψ₁ ψ₂)
    (fun ψ => by
      change L₀_lin (e.symm ψ) ≤ ‖(ψ : K →ᵇ ℝ)‖
      have h_eq : Φ_map (e.symm ψ) = (ψ : K →ᵇ ℝ) := by
        change (e (e.symm ψ) : K →ᵇ ℝ) = ψ
        simp
      rw [← h_eq]
      exact hL₀_bound _)
  have hΛ_one : Λ 1 = 1 := by
    have h1_eq : (1 : K →ᵇ ℝ) = Φ_map 1 := by ext x; rfl
    have h_mem : (1 : K →ᵇ ℝ) ∈ p := ⟨1, h1_eq.symm⟩
    have h_ext := hΛ_ext ⟨1, h_mem⟩
    have h_symm : e.symm ⟨1, h_mem⟩ = 1 := by
      apply e.injective
      rw [e.apply_symm_apply]
      ext x
      rfl
    calc Λ 1 = f_pmap ⟨1, h_mem⟩ := h_ext
      _ = L₀_lin (e.symm ⟨1, h_mem⟩) := rfl
      _ = L₀_lin 1 := by rw [h_symm]
      _ = ∫ _ : I, (1 : ℝ) ∂ν := rfl
      _ = 1 := by simp [measureReal_def, hν_univ]
  have hΛ_pos : ∀ ψ : K →ᵇ ℝ, (∀ x : K, 0 ≤ ψ x) → 0 ≤ Λ ψ := by
    intro ψ hψ
    let M := ‖ψ‖
    have h_diff_norm : ‖M • (1 : K →ᵇ ℝ) - ψ‖ ≤ M := by
      rw [BoundedContinuousFunction.norm_le (norm_nonneg ψ)]
      intro x
      have hx0 : 0 ≤ ψ x := hψ x
      have hxM : ψ x ≤ M := by
        calc ψ x ≤ |ψ x| := le_abs_self _
          _ ≤ M := ψ.norm_coe_le_norm x
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
        BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (sub_nonneg.mpr hxM)]
      linarith
    have h_bound : Λ (M • (1 : K →ᵇ ℝ) - ψ) ≤ M :=
      (hΛ_bound _).trans h_diff_norm
    have h_lin : Λ (M • (1 : K →ᵇ ℝ) - ψ) = M - Λ ψ := by
      rw [map_sub, map_smul, hΛ_one, smul_eq_mul, mul_one]
    linarith
  let Λ_pos : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun ψ => Λ (BoundedContinuousFunction.mkOfCompact ψ.toContinuousMap)
      map_add' := fun ψ₁ ψ₂ => by
        rw [← Λ.map_add]
        congr 1
      map_smul' := fun c ψ => by
        rw [← Λ.map_smul]
        congr 1
      monotone' := fun ψ₁ ψ₂ hle => by
        have h_sub := hΛ_pos (BoundedContinuousFunction.mkOfCompact (ψ₂.toContinuousMap - ψ₁.toContinuousMap))
          fun x => sub_nonneg.mpr (hle x)
        have h_eq : BoundedContinuousFunction.mkOfCompact (ψ₂.toContinuousMap - ψ₁.toContinuousMap) =
            BoundedContinuousFunction.mkOfCompact ψ₂.toContinuousMap -
            BoundedContinuousFunction.mkOfCompact ψ₁.toContinuousMap := by
          ext x; rfl
        rw [h_eq, map_sub] at h_sub
        linarith }
  let lam : Measure K := RealRMK.rieszMeasure Λ_pos
  have h_lam_map : lam.map g = ν := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
    let φb : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ.toContinuousMap
    let ψc : C_c(K, ℝ) :=
      { toFun := (Φ_map φb).toContinuousMap
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    have h_int_map : ∫ y : I, φ y ∂(lam.map g) = ∫ x : K, φ (g x) ∂lam :=
      integral_map g.continuous.aemeasurable φ.continuous.aestronglyMeasurable
    have h_eq_ψ : (fun x : K => φ (g x)) = fun x : K => ψc x := rfl
    rw [h_int_map, h_eq_ψ, RealRMK.integral_rieszMeasure Λ_pos ψc]
    have h_mk : BoundedContinuousFunction.mkOfCompact ψc.toContinuousMap = Φ_map φb := by
      ext x; rfl
    change Λ (BoundedContinuousFunction.mkOfCompact ψc.toContinuousMap) = ∫ y : I, φ y ∂ν
    rw [h_mk]
    have h_mem : Φ_map φb ∈ p := ⟨φb, rfl⟩
    have h_symm : e.symm ⟨Φ_map φb, h_mem⟩ = φb := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    calc Λ (Φ_map φb) = f_pmap ⟨Φ_map φb, h_mem⟩ := hΛ_ext ⟨Φ_map φb, h_mem⟩
      _ = L₀_lin (e.symm ⟨Φ_map φb, h_mem⟩) := rfl
      _ = L₀_lin φb := by rw [h_symm]
      _ = ∫ y : I, φ y ∂ν := rfl
  -- Now use completeness of `μ` on `K` to make every subset of `K` Borel, contradicting Vitali!
  obtain ⟨V, hV_not⟩ := Mo87983Proof.exists_not_nullMeasurable_vitali
  have hK_emb : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtype_coe hK_closed.measurableSet
  have h_all_borel : ∀ E : Set K, MeasurableSet E := by
    intro E
    have hμ0 : μ (Subtype.val '' E) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (Subtype.val '' E) ≤ μ K := measure_mono (Subtype.coe_image_subset K E)
        _ = 0 := hK_zero
    have h_im_m : MeasurableSet (Subtype.val '' E) := h_comp.out _ hμ0
    have h_pre : Subtype.val ⁻¹' (Subtype.val '' E) = E :=
      Set.preimage_image_eq E Subtype.val_injective
    rw [← h_pre]
    exact h_im_m.preimage continuous_subtype_val.measurable
  have h_approx : ∀ s : Set I, ∃ B : Set I, MeasurableSet B ∧ B ⊆ s ∧ lam (g ⁻¹' s) ≤ ν B := by
    intro s
    have hs_m : MeasurableSet (g ⁻¹' s) := h_all_borel (g ⁻¹' s)
    have h_ex : ∀ n : ℕ, ∃ C : Set K, C ⊆ g ⁻¹' s ∧ IsCompact C ∧
        lam (g ⁻¹' s) < lam C + (1 / ((n + 1 : ℕ) : ENNReal)) := by
      intro n
      exact hs_m.exists_isCompact_lt_add (measure_ne_top lam _)
        (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top (n + 1))).ne'
    choose C hC_sub hC_comp hC_lt using h_ex
    let B : Set I := ⋃ n : ℕ, g '' C n
    refine ⟨B, ?_, ?_, ?_⟩
    · exact MeasurableSet.iUnion fun n => (hC_comp n).image g.continuous |>.isClosed.measurableSet
    · refine Set.iUnion_subset fun n y hy => ?_
      rcases hy with ⟨x, hx, rfl⟩
      exact hC_sub n hx
    · have h_le_n : ∀ n : ℕ, lam (g ⁻¹' s) ≤ ν B + (1 / ((n + 1 : ℕ) : ENNReal)) := by
        intro n
        have h_c_le : lam (C n) ≤ ν B := by
          have h_sub_pre : C n ⊆ g ⁻¹' B := by
            intro x hx
            exact Set.mem_iUnion.mpr ⟨n, x, hx, rfl⟩
          calc lam (C n) ≤ lam (g ⁻¹' B) := measure_mono h_sub_pre
            _ = (lam.map g) B := (Measure.map_apply g.continuous.measurable
                (MeasurableSet.iUnion fun k =>
                  (hC_comp k).image g.continuous |>.isClosed.measurableSet)).symm
            _ = ν B := by rw [h_lam_map]
        exact (hC_lt n).le.trans (add_le_add h_c_le le_rfl)
      have h_tend : Tendsto (fun n : ℕ => ν B + (1 / ((n + 1 : ℕ) : ENNReal))) atTop (nhds (ν B)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ENNReal))) atTop (nhds 0) := by
          simp_rw [one_div]
          exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa using tendsto_const_nhds.add h0
      exact ge_of_tendsto h_tend (Eventually.of_forall h_le_n)
  obtain ⟨B, hB_m, hB_sub, hB_le⟩ := h_approx V
  obtain ⟨C, hC_m, hC_sub, hC_le⟩ := h_approx Vᶜ
  have hBC_disj : Disjoint B C :=
    Set.disjoint_of_subset hB_sub hC_sub disjoint_compl_right
  have h_sum_lam : lam (g ⁻¹' V) + lam (g ⁻¹' Vᶜ) = lam Set.univ := by
    rw [Set.preimage_compl]
    exact measure_add_measure_compl (h_all_borel (g ⁻¹' V))
  have h_lam_univ : lam Set.univ = 1 := by
    calc lam Set.univ = lam (g ⁻¹' Set.univ) := by simp
      _ = (lam.map g) Set.univ := (Measure.map_apply g.continuous.measurable MeasurableSet.univ).symm
      _ = ν Set.univ := by rw [h_lam_map]
      _ = 1 := hν_univ
  have h_sum_nu : ν B + ν C = 1 := by
    apply le_antisymm
    · rw [← measure_union hBC_disj hC_m]
      calc ν (B ∪ C) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := hν_univ
    · calc (1 : ENNReal) = lam Set.univ := h_lam_univ.symm
        _ = lam (g ⁻¹' V) + lam (g ⁻¹' Vᶜ) := h_sum_lam.symm
        _ ≤ ν B + ν C := add_le_add hB_le hC_le
  have h_compl_zero : ν (B ∪ C)ᶜ = 0 := by
    have h_add : ν (B ∪ C) + ν (B ∪ C)ᶜ = ν Set.univ := measure_add_measure_compl (hB_m.union hC_m)
    rw [measure_union hBC_disj hC_m, h_sum_nu, hν_univ] at h_add
    have h_add' : (1 : ENNReal) + ν (B ∪ C)ᶜ = 1 + 0 := by simpa using h_add
    have h1_top : (1 : ENNReal) ≠ ⊤ := by simp
    exact (ENNReal.add_right_inj h1_top).mp h_add'
  have h_vitali_null : NullMeasurableSet (Subtype.val '' V) (volume : Measure ℝ) := by
    let B' : Set ℝ := Subtype.val '' B
    let C' : Set ℝ := Set.Icc (0 : ℝ) 1 \ Subtype.val '' C
    have hB'_m : MeasurableSet B' := hI_emb.measurableSet_image.mpr hB_m
    have h_sub1 : B' ⊆ Subtype.val '' V := Set.image_mono hB_sub
    have h_sub2 : Subtype.val '' V ⊆ C' := by
      rintro _ ⟨y, hyV, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨z, hzC, hz_eq⟩
      have hyz : y = z := Subtype.ext hz_eq.symm
      subst hyz
      exact hC_sub hzC hyV
    have h_diff_zero : volume (C' \ B') = 0 := by
      have h_eq : C' \ B' = Subtype.val '' (B ∪ C)ᶜ := by
        ext x
        simp only [C', B', Set.mem_sdiff, Set.mem_image, Set.mem_compl_iff, Set.mem_union,
          not_exists, not_and, not_or]
        constructor
        · rintro ⟨⟨hxI, hxC⟩, hxB⟩
          refine ⟨⟨x, hxI⟩, ⟨fun h => hxB ⟨x, hxI⟩ h rfl, fun h => hxC ⟨x, hxI⟩ h rfl⟩, rfl⟩
        · rintro ⟨y, ⟨hyB, hyC⟩, rfl⟩
          refine ⟨⟨y.2, fun z hz h => hyC (Subtype.ext h.symm ▸ hz)⟩,
            fun z hz h => hyB (Subtype.ext h.symm ▸ hz)⟩
      rw [h_eq]
      calc volume (Subtype.val '' (B ∪ C)ᶜ)
          = ν (B ∪ C)ᶜ := (hI_emb.comap_apply _ _).symm
        _ = 0 := h_compl_zero
    have h_sdiff_zero : volume ((Subtype.val '' V) \ B') = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left h_sub2) h_diff_zero
    rw [← Set.union_sdiff_cancel h_sub1]
    exact hB'_m.nullMeasurableSet.union_null h_sdiff_zero
  exact hV_not h_vitali_null
