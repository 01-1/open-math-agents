import OMAStatements.S_mo_330529

/-!
# Proof of mo-330529 (Generalization of du Bois-Reymond Lemma into dimension 2)

Let `μ = volume.restrict (Ioo a b)` and `ν = μ.prod μ`. Given `g ∈ L¹(ν)` orthogonal to all
mixed partials `∂²φ / ∂x∂y` of test functions `φ ∈ C_c^∞((a, b) × (a, b))`:
1. Pick a smooth compactly supported bump `ψ₀` supported in `(a, b)` with `∫ ψ₀ dμ = 1`.
2. Define `p x := ∫ y, g (x, y) * ψ₀ y ∂μ`, `q y := ∫ x, g (x, y) * ψ₀ x ∂μ`,
   `c := ∫ z, g z * (ψ₀ z.1 * ψ₀ z.2) ∂ν`, and `h z := g z - p z.1 - q z.2 + c`.
3. For any smooth compactly supported `u, v` with `tsupport ⊆ Ioo a b`, form the zero-integral
   adjustments `U₀ x = u x - (∫ u dμ) * ψ₀ x`, `V₀ y = v y - (∫ v dμ) * ψ₀ y`, and their
   primitives `U x = ∫ t in a..x, U₀ t`, `V y = ∫ t in a..y, V₀ t`. Then
   `φ (x, y) = U x * V y` is admissible with `mixedPartial φ (x, y) = U₀ x * V₀ y`, and Fubini
   gives `∫ z, h z * (u z.1 * v z.2) ∂ν = ∫ z, g z * (U₀ z.1 * V₀ z.2) ∂ν = 0`.
4. Approximating indicators of rational open intervals `Ioo c₁ d₁` and `Ioo c₂ d₂` inside `(a, b)`
   by `ContDiffBump` sequences and applying dominated convergence gives
   `∫ z in Ioo c₁ d₁ ×ˢ Ioo c₂ d₂, h z ∂ν = 0`.
5. A 1D π-λ lemma on `Real.borel_eq_generateFrom_Ioo_rat` applied twice via Fubini and
   `Measure.ae_prod_iff_ae_ae` yields `h =ᵐ[ν] 0`, i.e., `g z = 1 * p z.1 + 1 * q z.2 + (-c)`
   for `ν`-almost every `z`.
-/

namespace OMA.P_mo_330529

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff

open OMA.S_mo_330529

private lemma intervalMeasure_isFiniteMeasure (a b : ℝ) :
    IsFiniteMeasure (intervalMeasure a b) := by
  unfold intervalMeasure
  exact ⟨by simp [Real.volume_Ioo]⟩

private lemma exists_bound_of_continuous_hasCompactSupport {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hfx]

private lemma integrable_mul_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w : α → ℝ} (hf : Integrable f μ) (hw_meas : AEStronglyMeasurable w μ)
    {C : ℝ} (hw_bdd : ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun x => f x * w x) μ := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hw_meas) ?_
  filter_upwards with x
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hw_bdd x) (norm_nonneg _)

/-- Build a normalized smooth bump `ψ₀` supported inside `Ioo a b` with `∫ ψ₀ dμ = 1`. -/
private lemma exists_unit_bump {a b : ℝ} (hab : a < b) :
    ∃ ψ₀ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ₀ ∧ HasCompactSupport ψ₀ ∧ tsupport ψ₀ ⊆ Ioo a b ∧
      ∫ x, ψ₀ x ∂(intervalMeasure a b) = 1 := by
  let m : ℝ := (a + b) / 2
  let b0 : ContDiffBump m :=
    { rIn := (b - a) / 8
      rOut := (b - a) / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have htsupp_sub : tsupport b0 ⊆ Ioo a b := by
    rw [b0.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    constructor <;> dsimp only [m, b0] at hx <;> linarith [hx.1, hx.2]
  have hint_eq : ∫ x, b0 x ∂(intervalMeasure a b) = ∫ x, b0 x := by
    unfold intervalMeasure
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    by_cases hx : x ∈ Ioo a b
    · simp [hx]
    · have hnot : x ∉ tsupport b0 := fun h => hx (htsupp_sub h)
      simp [hx, image_eq_zero_of_notMem_tsupport hnot]
  have hpos : 0 < ∫ x, b0 x ∂(intervalMeasure a b) := by
    rw [hint_eq]
    exact b0.integral_pos
  let c : ℝ := (∫ x, b0 x ∂(intervalMeasure a b))⁻¹
  refine ⟨fun x => c * b0 x, b0.contDiff.const_smul c, b0.hasCompactSupport.mul_left, ?_, ?_⟩
  · refine Subset.trans ?_ htsupp_sub
    exact closure_mono (fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h => hx (by simp [h]))
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

/-- Primitive of a smooth zero-integral test function supported in `Ioo a b` stays smooth and
compactly supported inside `Ioo a b`. -/
private lemma primitive_of_zero_integral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ Ioo a b) (hf_zero : ∫ x, f x ∂(intervalMeasure a b) = 0) :
    let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
    (∀ x, HasDerivAt F (f x) x) ∧ ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Ioo a b := by
  intro F
  have hf_cont : Continuous f := hf_smooth.continuous
  have hderiv : ∀ x, HasDerivAt F (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable a x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have hF_diff : Differentiable ℝ F := fun x => (hderiv x).differentiableAt
  have hF_deriv_eq : deriv F = f := funext fun x => (hderiv x).deriv
  have hF_smooth : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨hF_diff, hF_deriv_eq.symm ▸ hf_smooth⟩
  have hbounds : ∃ a' b' : ℝ, a < a' ∧ b' < b ∧ tsupport f ⊆ Icc a' b' := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨a', ha'mem, ha'min⟩ := hf_supp.isCompact.exists_isMinOn hne continuousOn_id
      obtain ⟨b', hb'mem, hb'max⟩ := hf_supp.isCompact.exists_isMaxOn hne continuousOn_id
      exact ⟨a', b', (hf_tsupp ha'mem).1, (hf_tsupp hb'mem).2,
        fun x hx => ⟨ha'min hx, hb'max hx⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨(a + b) / 2, (a + b) / 2, by linarith, by linarith, by simp [hne]⟩
  obtain ⟨a', b', ha', hb', hsub⟩ := hbounds
  have hint_ab : ∫ t in a..b, f t = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact hf_zero
  have hsupp_F : Function.support F ⊆ Icc a' b' := by
    intro x hx
    by_contra hnot
    apply hx
    have hcases : x < a' ∨ b' < x := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hnot
    rcases hcases with hlt | hgt
    · change ∫ t in a..x, f t = 0
      rw [← intervalIntegral.integral_zero (a := a) (b := x) (μ := volume)]
      apply intervalIntegral.integral_congr
      intro t ht
      have hta : t < a' := by
        rcases le_total a x with hax | hxa
        · rw [Set.uIcc_of_le hax] at ht; linarith [ht.2]
        · rw [Set.uIcc_of_ge hxa] at ht; linarith [ht.2]
      exact image_eq_zero_of_notMem_tsupport fun hm => not_lt.mpr (hsub hm).1 hta
    · change ∫ t in a..x, f t = 0
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable a b) (hf_cont.intervalIntegrable b x), hint_ab, zero_add]
      rw [← intervalIntegral.integral_zero (a := b) (b := x) (μ := volume)]
      apply intervalIntegral.integral_congr
      intro t ht
      have htb : b' < t := by
        rcases le_total b x with hbx | hxb
        · rw [Set.uIcc_of_le hbx] at ht; linarith [ht.1]
        · rw [Set.uIcc_of_ge hxb] at ht; linarith [ht.1]
      exact image_eq_zero_of_notMem_tsupport fun hm => not_lt.mpr (hsub hm).2 htb
  have htsupp_F : tsupport F ⊆ Icc a' b' := closure_minimal hsupp_F isClosed_Icc
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_F
  refine ⟨hderiv, hF_smooth, hF_supp, Subset.trans htsupp_F ?_⟩
  intro x hx
  exact ⟨lt_of_lt_of_le ha' hx.1, lt_of_le_of_lt hx.2 hb'⟩

/-- Smooth bump sequence approximating the indicator of `Ioo c d`. -/
private noncomputable def rectBump {c d : ℝ} (hcd : c < d) (n : ℕ) : ContDiffBump ((c + d) / 2) where
  rIn := (d - c) / 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  rOut := (d - c) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hhalf : 0 < (d - c) / 2 := by linarith
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith

private lemma rectBump_tsupport_subset {a b c d : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (n : ℕ) : tsupport (rectBump hcd n) ⊆ Ioo a b := by
  rw [(rectBump hcd n).tsupport_eq, Real.closedBall_eq_Icc]
  intro x hx
  dsimp only [rectBump] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma tendsto_rectBump {c d : ℝ} (hcd : c < d) (x : ℝ) :
    Tendsto (fun n : ℕ => rectBump hcd n x) atTop (𝓝 ((Ioo c d).indicator (1 : ℝ → ℝ) x)) := by
  by_cases hx : x ∈ Ioo c d
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hdist : dist x ((c + d) / 2) < (d - c) / 2 := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgap : 0 < (d - c) / 2 - dist x ((c + d) / 2) := sub_pos.mpr hdist
    obtain ⟨N, hN⟩ := exists_nat_gt (((d - c) / 2) / ((d - c) / 2 - dist x ((c + d) / 2)))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    apply (rectBump hcd n).one_of_mem_closedBall
    rw [mem_closedBall]
    dsimp only [rectBump]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [le_div_iff₀ hden]
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hmul : (d - c) / 2 < ((d - c) / 2 - dist x ((c + d) / 2)) * ((n : ℝ) + 2) := by
      have h1 : (d - c) / 2 < (N : ℝ) * ((d - c) / 2 - dist x ((c + d) / 2)) :=
        (div_lt_iff₀ hgap).mp hN
      nlinarith
    linarith
  · rw [indicator_of_notMem hx]
    have hzero : ∀ n : ℕ, rectBump hcd n x = 0 := fun n => by
      have hnot : x ∉ Function.support (rectBump hcd n) := by
        rw [(rectBump hcd n).support_eq, Real.ball_eq_Ioo]
        dsimp only [rectBump]
        intro hm
        exact hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
      exact Function.notMem_support.mp hnot
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- 1D vanishing lemma: an `L¹(Ioo a b)` function whose integral vanishes on every rational open
subinterval `(c, d) ⊆ (a, b)` is almost everywhere zero on `(a, b)`. -/
private lemma ae_eq_zero_of_forall_rat_Ioo {a b : ℝ} {F : ℝ → ℝ}
    (hF : Integrable F (intervalMeasure a b))
    (hzero : ∀ c d : ℚ, a < (c : ℝ) → c < d → (d : ℝ) < b →
      ∫ x in Ioo (c : ℝ) (d : ℝ), F x ∂(intervalMeasure a b) = 0) :
    F =ᵐ[intervalMeasure a b] 0 := by
  have : IsFiniteMeasure (intervalMeasure a b) := intervalMeasure_isFiniteMeasure a b
  have hIoo_all : ∀ c d : ℝ, ∫ x in Ioo c d, F x ∂(intervalMeasure a b) = 0 := by
    intro c d
    have hrestrict :
        (intervalMeasure a b).restrict (Ioo c d) =
          (intervalMeasure a b).restrict (Ioo (max a c) (min b d)) := by
      unfold intervalMeasure
      rw [Measure.restrict_restrict measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, Ioo_inter_Ioo]
      congr 1
      ext x
      simp only [mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    rw [hrestrict]
    set u := max a c
    set v := min b d
    by_cases huv : u < v
    · have ha_le : a ≤ u := le_max_left a c
      have hv_le : v ≤ b := min_le_left b d
      have hr0 : ∀ n : ℕ, ∃ q : ℚ, u < (q : ℝ) ∧ (q : ℝ) < u + (v - u) / ((n : ℝ) + 3) :=
        fun n => exists_rat_btwn (by
          have : 0 < (v - u) / ((n : ℝ) + 3) := by positivity
          linarith)
      have hs0 : ∀ n : ℕ, ∃ q : ℚ, v - (v - u) / ((n : ℝ) + 3) < (q : ℝ) ∧ (q : ℝ) < v :=
        fun n => exists_rat_btwn (by
          have : 0 < (v - u) / ((n : ℝ) + 3) := by positivity
          linarith)
      choose r0 hr0_lo hr0_hi using hr0
      choose s0 hs0_lo hs0_hi using hs0
      let r : ℕ → ℚ := fun n =>
        ((Finset.range (n + 1)).image r0).min' (by simp)
      let s : ℕ → ℚ := fun n =>
        ((Finset.range (n + 1)).image s0).max' (by simp)
      have hr_lo : ∀ n : ℕ, u < (r n : ℝ) := by
        intro n
        have hmem : r n ∈ (Finset.range (n + 1)).image r0 := Finset.min'_mem _ _
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        rw [← hk]
        exact hr0_lo k
      have hr_hi : ∀ n : ℕ, (r n : ℝ) ≤ (r0 n : ℝ) := by
        intro n
        exact Rat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem r0 (by simp)))
      have hs_hi : ∀ n : ℕ, (s n : ℝ) < v := by
        intro n
        have hmem : s n ∈ (Finset.range (n + 1)).image s0 := Finset.max'_mem _ _
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        rw [← hk]
        exact hs0_hi k
      have hs_lo : ∀ n : ℕ, (s0 n : ℝ) ≤ (s n : ℝ) := by
        intro n
        exact Rat.cast_le.mpr (Finset.le_max' _ _ (Finset.mem_image_of_mem s0 (by simp)))
      have hgap : ∀ n : ℕ, (r n : ℝ) < (s n : ℝ) := by
        intro n
        have hstep : u + (v - u) / ((n : ℝ) + 3) < v - (v - u) / ((n : ℝ) + 3) := by
          have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          have h2 : 2 * (v - u) < (v - u) * ((n : ℝ) + 3) := by nlinarith
          have hdiv : 2 * ((v - u) / ((n : ℝ) + 3)) < v - u := by
            rw [mul_div_assoc', div_lt_iff₀ hden]
            exact h2
          linarith
        linarith [hr_hi n, hr0_hi n, hs0_lo n, hs_lo n]
      have hmono : Monotone (fun n => Ioo (r n : ℝ) (s n : ℝ)) := by
        intro m n hmn x hx
        have hsub_fin : (Finset.range (m + 1)).image r0 ⊆ (Finset.range (n + 1)).image r0 :=
          Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
        have hsub_fin' : (Finset.range (m + 1)).image s0 ⊆ (Finset.range (n + 1)).image s0 :=
          Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
        have hr_anti : (r n : ℝ) ≤ (r m : ℝ) := by
          exact Rat.cast_le.mpr (Finset.min'_le _ _ (hsub_fin (Finset.min'_mem _ _)))
        have hs_mono : (s m : ℝ) ≤ (s n : ℝ) := by
          exact Rat.cast_le.mpr (Finset.le_max' _ _ (hsub_fin' (Finset.max'_mem _ _)))
        exact ⟨lt_of_le_of_lt hr_anti hx.1, lt_of_lt_of_le hx.2 hs_mono⟩
      have hunion : Ioo u v = ⋃ n : ℕ, Ioo (r n : ℝ) (s n : ℝ) := by
        ext x
        simp only [mem_iUnion, mem_Ioo]
        constructor
        · intro hx
          have hmin : 0 < min (x - u) (v - x) := lt_min (by linarith) (by linarith)
          obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / min (x - u) (v - x))
          refine ⟨n, ?_, ?_⟩
          · have hlt : (v - u) / ((n : ℝ) + 3) < min (x - u) (v - x) := by
              have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
              rw [div_lt_iff₀ hden]
              have h1 : v - u < (n : ℝ) * min (x - u) (v - x) := (div_lt_iff₀ hmin).mp hn
              nlinarith
            have hle1 : min (x - u) (v - x) ≤ x - u := min_le_left _ _
            linarith [hr_hi n, hr0_hi n]
          · have hlt : (v - u) / ((n : ℝ) + 3) < min (x - u) (v - x) := by
              have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
              rw [div_lt_iff₀ hden]
              have h1 : v - u < (n : ℝ) * min (x - u) (v - x) := (div_lt_iff₀ hmin).mp hn
              nlinarith
            have hle2 : min (x - u) (v - x) ≤ v - x := min_le_right _ _
            linarith [hs_lo n, hs0_lo n]
        · rintro ⟨n, hx1, hx2⟩
          exact ⟨lt_trans (hr_lo n) hx1, lt_trans hx2 (hs_hi n)⟩
      rw [hunion]
      have htend := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hmono
        hF.integrableOn
      have hterm : ∀ n : ℕ, ∫ x in Ioo (r n : ℝ) (s n : ℝ), F x ∂(intervalMeasure a b) = 0 :=
        fun n => hzero (r n) (s n) (lt_of_le_of_lt ha_le (hr_lo n))
          (Rat.cast_lt.mp (hgap n)) (lt_of_lt_of_le (hs_hi n) hv_le)
      simp_rw [hterm] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    · rw [Ioo_eq_empty huv, setIntegral_empty]
  have htotal : ∫ x, F x ∂(intervalMeasure a b) = 0 := by
    have hself : (intervalMeasure a b).restrict (Ioo a b) = intervalMeasure a b := by
      unfold intervalMeasure
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_self]
    rw [← hself]
    exact hIoo_all a b
  have hpi : IsPiSystem (⋃ (p : ℚ) (q : ℚ) (_ : p < q), ({Ioo (p : ℝ) (q : ℝ)} : Set (Set ℝ))) := by
    intro s₁ hs₁ s₂ hs₂ hne
    simp only [mem_iUnion, mem_singleton_iff] at hs₁ hs₂ ⊢
    rcases hs₁ with ⟨p₁, q₁, _, rfl⟩
    rcases hs₂ with ⟨p₂, q₂, _, rfl⟩
    rw [Ioo_inter_Ioo] at hne ⊢
    rcases hne with ⟨x, hx1, hx2⟩
    have hpq : max p₁ p₂ < min q₁ q₂ := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_max, Rat.cast_min]
      exact lt_trans hx1 hx2
    refine ⟨max p₁ p₂, min q₁ q₂, hpq, ?_⟩
    rw [Rat.cast_max, Rat.cast_min]
  have hall : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, F x ∂(intervalMeasure a b) = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat) hpi
      (by simp) ?_ ?_ ?_ s hs
    · intro t ht
      simp only [mem_iUnion, mem_singleton_iff] at ht
      rcases ht with ⟨p, q, _, rfl⟩
      exact hIoo_all p q
    · intro t ht hzt
      have hadd := integral_add_compl ht hF
      linarith
    · intro f hdisj hmeas hzf
      rw [integral_iUnion hmeas hdisj hF.integrableOn]
      simp [hzf]
  exact hF.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => hall s hs)

theorem main_proved : type_of% @OMA.S_mo_330529.main := by
  intro a b hab g hg h0
  let μ : Measure ℝ := intervalMeasure a b
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  have : IsFiniteMeasure μ := intervalMeasure_isFiniteMeasure a b
  have : IsFiniteMeasure ν := inferInstance
  obtain ⟨ψ₀, hψ_smooth, hψ_supp, hψ_tsupp, hψ_int⟩ := exists_unit_bump hab
  have hψ_cont : Continuous ψ₀ := hψ_smooth.continuous
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_of_continuous_hasCompactSupport hψ_cont hψ_supp
  let p : ℝ → ℝ := fun x => ∫ y, g (x, y) * ψ₀ y ∂μ
  let q : ℝ → ℝ := fun y => ∫ x, g (x, y) * ψ₀ x ∂μ
  let c : ℝ := ∫ z, g z * (ψ₀ z.1 * ψ₀ z.2) ∂ν
  let h : ℝ × ℝ → ℝ := fun z => g z - p z.1 - q z.2 + c
  have hgψ₂ : Integrable (fun z : ℝ × ℝ => g z * ψ₀ z.2) ν :=
    integrable_mul_of_bdd hg (hψ_cont.comp continuous_snd).aestronglyMeasurable
      (fun z => hMψ z.2)
  have hgψ₁ : Integrable (fun z : ℝ × ℝ => g z * ψ₀ z.1) ν :=
    integrable_mul_of_bdd hg (hψ_cont.comp continuous_fst).aestronglyMeasurable
      (fun z => hMψ z.1)
  have hp_int : Integrable p μ := hgψ₂.integral_prod_left
  have hq_int : Integrable q μ := hgψ₁.integral_prod_right
  have hp_prod : Integrable (fun z : ℝ × ℝ => p z.1) ν :=
    hp_int.comp_fst μ
  have hq_prod : Integrable (fun z : ℝ × ℝ => q z.2) ν :=
    hq_int.comp_snd μ
  have hh_int : Integrable h ν :=
    ((hg.sub hp_prod).sub hq_prod).add (integrable_const c)
  -- Step 3: orthogonality of `h` against all separable smooth test functions `u(x) * v(y)`
  have hsep :
      ∀ (u v : ℝ → ℝ),
        ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Ioo a b →
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioo a b →
        ∫ z, h z * (u z.1 * v z.2) ∂ν = 0 := by
    intro u v hu_sm hu_supp hu_ts hv_sm hv_supp hv_ts
    have hu_cont : Continuous u := hu_sm.continuous
    have hv_cont : Continuous v := hv_sm.continuous
    obtain ⟨Mu, hMu_nn, hMu⟩ := exists_bound_of_continuous_hasCompactSupport hu_cont hu_supp
    obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_of_continuous_hasCompactSupport hv_cont hv_supp
    have hu_int : Integrable u μ := hu_cont.integrable_of_hasCompactSupport hu_supp
    have hv_int : Integrable v μ := hv_cont.integrable_of_hasCompactSupport hv_supp
    let Iu : ℝ := ∫ x, u x ∂μ
    let Iv : ℝ := ∫ y, v y ∂μ
    let U₀ : ℝ → ℝ := fun x => u x - Iu * ψ₀ x
    let V₀ : ℝ → ℝ := fun y => v y - Iv * ψ₀ y
    have hU₀_sm : ContDiff ℝ ∞ U₀ := hu_sm.sub (hψ_smooth.const_smul Iu)
    have hV₀_sm : ContDiff ℝ ∞ V₀ := hv_sm.sub (hψ_smooth.const_smul Iv)
    have hU₀_supp : HasCompactSupport U₀ := hu_supp.sub hψ_supp.mul_left
    have hV₀_supp : HasCompactSupport V₀ := hv_supp.sub hψ_supp.mul_left
    have hU₀_ts : tsupport U₀ ⊆ Ioo a b := by
      refine Subset.trans (tsupport_sub u (fun x => Iu * ψ₀ x)) (union_subset hu_ts ?_)
      exact Subset.trans (tsupport_mul_subset_right (f := fun _ => Iu) (g := ψ₀)) hψ_tsupp
    have hV₀_ts : tsupport V₀ ⊆ Ioo a b := by
      refine Subset.trans (tsupport_sub v (fun y => Iv * ψ₀ y)) (union_subset hv_ts ?_)
      exact Subset.trans (tsupport_mul_subset_right (f := fun _ => Iv) (g := ψ₀)) hψ_tsupp
    have hU₀_zero : ∫ x, U₀ x ∂μ = 0 := by
      have hψ_int_i : Integrable ψ₀ μ := hψ_cont.integrable_of_hasCompactSupport hψ_supp
      change ∫ x, (u x - Iu * ψ₀ x) ∂μ = 0
      rw [integral_sub hu_int (hψ_int_i.const_mul Iu), integral_const_mul, hψ_int, mul_one,
        sub_self]
    have hV₀_zero : ∫ y, V₀ y ∂μ = 0 := by
      have hψ_int_i : Integrable ψ₀ μ := hψ_cont.integrable_of_hasCompactSupport hψ_supp
      change ∫ y, (v y - Iv * ψ₀ y) ∂μ = 0
      rw [integral_sub hv_int (hψ_int_i.const_mul Iv), integral_const_mul, hψ_int, mul_one,
        sub_self]
    obtain ⟨hU_deriv, hU_sm, hU_supp, hU_ts⟩ :=
      primitive_of_zero_integral hab hU₀_sm hU₀_supp hU₀_ts hU₀_zero
    obtain ⟨hV_deriv, hV_sm, hV_supp, hV_ts⟩ :=
      primitive_of_zero_integral hab hV₀_sm hV₀_supp hV₀_ts hV₀_zero
    let U : ℝ → ℝ := fun x => ∫ t in a..x, U₀ t
    let V : ℝ → ℝ := fun y => ∫ t in a..y, V₀ t
    let φ : ℝ × ℝ → ℝ := fun z => U z.1 * V z.2
    have hφ_sm : ContDiff ℝ ∞ φ := (hU_sm.comp contDiff_fst).mul (hV_sm.comp contDiff_snd)
    have hφ_supp_sub : Function.support φ ⊆ tsupport U ×ˢ tsupport V := by
      intro z hz
      simp only [Function.mem_support, φ, mul_ne_zero_iff] at hz
      exact ⟨subset_tsupport U hz.1, subset_tsupport V hz.2⟩
    have hφ_supp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (hU_supp.isCompact.prod hV_supp.isCompact)
        hφ_supp_sub
    have hφ_ts : tsupport φ ⊆ Ioo a b ×ˢ Ioo a b :=
      Subset.trans (closure_minimal hφ_supp_sub (isClosed_tsupport U |>.prod (isClosed_tsupport V)))
        (prod_mono hU_ts hV_ts)
    have hmix : ∀ z : ℝ × ℝ, mixedPartial φ z = U₀ z.1 * V₀ z.2 := by
      intro z
      unfold mixedPartial φ
      have hinner : ∀ x : ℝ, deriv (fun y => U x * V y) z.2 = U x * V₀ z.2 := fun x =>
        ((hV_deriv z.2).const_mul (U x)).deriv
      simp_rw [hinner]
      exact ((hU_deriv z.1).mul_const (V₀ z.2)).deriv
    have hgUV : ∫ z, g z * (U₀ z.1 * V₀ z.2) ∂ν = 0 := by
      simpa [hmix] using h0 φ hφ_sm hφ_supp hφ_ts
    -- Integrability of the four expanded terms
    have hguv : Integrable (fun z : ℝ × ℝ => g z * (u z.1 * v z.2)) ν :=
      integrable_mul_of_bdd hg
        ((hu_cont.comp continuous_fst).mul (hv_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMu z.1) (hMv z.2) (norm_nonneg _) hMu_nn))
    have hguψ : Integrable (fun z : ℝ × ℝ => g z * (u z.1 * ψ₀ z.2)) ν :=
      integrable_mul_of_bdd hg
        ((hu_cont.comp continuous_fst).mul (hψ_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMu z.1) (hMψ z.2) (norm_nonneg _) hMu_nn))
    have hgψv : Integrable (fun z : ℝ × ℝ => g z * (ψ₀ z.1 * v z.2)) ν :=
      integrable_mul_of_bdd hg
        ((hψ_cont.comp continuous_fst).mul (hv_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMψ z.1) (hMv z.2) (norm_nonneg _) hMψ_nn))
    have hgψψ : Integrable (fun z : ℝ × ℝ => g z * (ψ₀ z.1 * ψ₀ z.2)) ν :=
      integrable_mul_of_bdd hg
        ((hψ_cont.comp continuous_fst).mul (hψ_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMψ z.1) (hMψ z.2) (norm_nonneg _) hMψ_nn))
    have hpuv : Integrable (fun z : ℝ × ℝ => p z.1 * (u z.1 * v z.2)) ν :=
      integrable_mul_of_bdd hp_prod
        ((hu_cont.comp continuous_fst).mul (hv_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMu z.1) (hMv z.2) (norm_nonneg _) hMu_nn))
    have hquv : Integrable (fun z : ℝ × ℝ => q z.2 * (u z.1 * v z.2)) ν :=
      integrable_mul_of_bdd hq_prod
        ((hu_cont.comp continuous_fst).mul (hv_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMu z.1) (hMv z.2) (norm_nonneg _) hMu_nn))
    have hcuv : Integrable (fun z : ℝ × ℝ => c * (u z.1 * v z.2)) ν :=
      integrable_mul_of_bdd (integrable_const c)
        ((hu_cont.comp continuous_fst).mul (hv_cont.comp continuous_snd)).aestronglyMeasurable
        (fun z => (norm_mul _ _).le.trans (mul_le_mul (hMu z.1) (hMv z.2) (norm_nonneg _) hMu_nn))
    have hterm_p :
        ∫ z, p z.1 * (u z.1 * v z.2) ∂ν = Iv * ∫ z, g z * (u z.1 * ψ₀ z.2) ∂ν := by
      have h1 : ∫ z, p z.1 * (u z.1 * v z.2) ∂ν = (∫ x, p x * u x ∂μ) * Iv := by
        have : (fun z : ℝ × ℝ => p z.1 * (u z.1 * v z.2)) =
            fun z => (p z.1 * u z.1) * v z.2 := funext fun z => by ring
        rw [this]
        exact integral_prod_mul (μ := μ) (ν := μ) (fun x => p x * u x) v
      have h2 : ∫ z, g z * (u z.1 * ψ₀ z.2) ∂ν = ∫ x, p x * u x ∂μ := by
        rw [integral_prod _ hguψ]
        congr 1
        ext x
        have : (fun y => g (x, y) * (u x * ψ₀ y)) = fun y => (g (x, y) * ψ₀ y) * u x :=
          funext fun y => by ring
        rw [this, integral_mul_const]
      rw [h1, h2, mul_comm]
    have hterm_q :
        ∫ z, q z.2 * (u z.1 * v z.2) ∂ν = Iu * ∫ z, g z * (ψ₀ z.1 * v z.2) ∂ν := by
      have h1 : ∫ z, q z.2 * (u z.1 * v z.2) ∂ν = Iu * ∫ y, q y * v y ∂μ := by
        have : (fun z : ℝ × ℝ => q z.2 * (u z.1 * v z.2)) =
            fun z => u z.1 * (q z.2 * v z.2) := funext fun z => by ring
        rw [this]
        exact integral_prod_mul (μ := μ) (ν := μ) u (fun y => q y * v y)
      have h2 : ∫ z, g z * (ψ₀ z.1 * v z.2) ∂ν = ∫ y, q y * v y ∂μ := by
        rw [integral_prod_symm _ hgψv]
        congr 1
        ext y
        have : (fun x => g (x, y) * (ψ₀ x * v y)) = fun x => (g (x, y) * ψ₀ x) * v y :=
          funext fun x => by ring
        rw [this, integral_mul_const]
      rw [h1, h2]
    have hterm_c : ∫ z, c * (u z.1 * v z.2) ∂ν = (Iu * Iv) * c := by
      rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := μ) u v, mul_comm]
    have hlhs :
        ∫ z, h z * (u z.1 * v z.2) ∂ν =
          (∫ z, g z * (u z.1 * v z.2) ∂ν) -
            Iv * (∫ z, g z * (u z.1 * ψ₀ z.2) ∂ν) -
            Iu * (∫ z, g z * (ψ₀ z.1 * v z.2) ∂ν) +
            (Iu * Iv) * c := by
      have hsplit : (fun z : ℝ × ℝ => h z * (u z.1 * v z.2)) =
          fun z => g z * (u z.1 * v z.2) - p z.1 * (u z.1 * v z.2) -
            q z.2 * (u z.1 * v z.2) + c * (u z.1 * v z.2) := funext fun z => by
        dsimp only [h]; ring
      have h12 : Integrable (fun z : ℝ × ℝ =>
          g z * (u z.1 * v z.2) - p z.1 * (u z.1 * v z.2)) ν := hguv.sub hpuv
      have h123 : Integrable (fun z : ℝ × ℝ =>
          g z * (u z.1 * v z.2) - p z.1 * (u z.1 * v z.2) - q z.2 * (u z.1 * v z.2)) ν :=
        h12.sub hquv
      rw [hsplit, integral_add h123 hcuv, integral_sub h12 hquv, integral_sub hguv hpuv,
        hterm_p, hterm_q, hterm_c]
    have hrhs :
        ∫ z, g z * (U₀ z.1 * V₀ z.2) ∂ν =
          (∫ z, g z * (u z.1 * v z.2) ∂ν) -
            Iv * (∫ z, g z * (u z.1 * ψ₀ z.2) ∂ν) -
            Iu * (∫ z, g z * (ψ₀ z.1 * v z.2) ∂ν) +
            (Iu * Iv) * c := by
      have hsplit : (fun z : ℝ × ℝ => g z * (U₀ z.1 * V₀ z.2)) =
          fun z => g z * (u z.1 * v z.2) - Iv * (g z * (u z.1 * ψ₀ z.2)) -
            Iu * (g z * (ψ₀ z.1 * v z.2)) + (Iu * Iv) * (g z * (ψ₀ z.1 * ψ₀ z.2)) :=
        funext fun z => by dsimp only [U₀, V₀]; ring
      have h12 : Integrable (fun z : ℝ × ℝ =>
          g z * (u z.1 * v z.2) - Iv * (g z * (u z.1 * ψ₀ z.2))) ν :=
        hguv.sub (hguψ.const_mul Iv)
      have h123 : Integrable (fun z : ℝ × ℝ =>
          g z * (u z.1 * v z.2) - Iv * (g z * (u z.1 * ψ₀ z.2)) -
            Iu * (g z * (ψ₀ z.1 * v z.2))) ν :=
        h12.sub (hgψv.const_mul Iu)
      rw [hsplit, integral_add h123 (hgψψ.const_mul (Iu * Iv)),
        integral_sub h12 (hgψv.const_mul Iu), integral_sub hguv (hguψ.const_mul Iv),
        integral_const_mul, integral_const_mul, integral_const_mul]
    linarith
  -- Step 4: pass to open rational rectangles via dominated convergence
  have hrect :
      ∀ (c₁ d₁ c₂ d₂ : ℚ),
        a < (c₁ : ℝ) → c₁ < d₁ → (d₁ : ℝ) < b →
        a < (c₂ : ℝ) → c₂ < d₂ → (d₂ : ℝ) < b →
        ∫ z in Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ Ioo (c₂ : ℝ) (d₂ : ℝ), h z ∂ν = 0 := by
    intro c₁ d₁ c₂ d₂ hc₁ hcd₁ hd₁ hc₂ hcd₂ hd₂
    have hcd₁' : (c₁ : ℝ) < (d₁ : ℝ) := Rat.cast_lt.mpr hcd₁
    have hcd₂' : (c₂ : ℝ) < (d₂ : ℝ) := Rat.cast_lt.mpr hcd₂
    let seq : ℕ → ℝ × ℝ → ℝ := fun n z => h z * (rectBump hcd₁' n z.1 * rectBump hcd₂' n z.2)
    have hseq_zero : ∀ n : ℕ, ∫ z, seq n z ∂ν = 0 := fun n =>
      hsep (rectBump hcd₁' n) (rectBump hcd₂' n)
        (rectBump hcd₁' n).contDiff (rectBump hcd₁' n).hasCompactSupport
        (rectBump_tsupport_subset hc₁ hcd₁' hd₁ n)
        (rectBump hcd₂' n).contDiff (rectBump hcd₂' n).hasCompactSupport
        (rectBump_tsupport_subset hc₂ hcd₂' hd₂ n)
    have htend :
        Tendsto (fun n : ℕ => ∫ z, seq n z ∂ν) atTop
          (𝓝 (∫ z, (Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ Ioo (c₂ : ℝ) (d₂ : ℝ)).indicator h z ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖h z‖) ?_ hh_int.norm ?_ ?_
      · intro n
        exact hh_int.aestronglyMeasurable.mul
          (((rectBump hcd₁' n).continuous.comp continuous_fst).mul
            ((rectBump hcd₂' n).continuous.comp continuous_snd)).aestronglyMeasurable
      · intro n
        filter_upwards with z
        rw [norm_mul, norm_mul]
        have h1 : ‖rectBump hcd₁' n z.1‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (rectBump hcd₁' n).nonneg]
          exact (rectBump hcd₁' n).le_one
        have h2 : ‖rectBump hcd₂' n z.2‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (rectBump hcd₂' n).nonneg]
          exact (rectBump hcd₂' n).le_one
        have h12 : ‖rectBump hcd₁' n z.1‖ * ‖rectBump hcd₂' n z.2‖ ≤ 1 := by
          simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        simpa using mul_le_mul_of_nonneg_left h12 (norm_nonneg (h z))
      · filter_upwards with z
        have hlim :
            Tendsto (fun n => seq n z) atTop
              (𝓝 (h z * ((Ioo (c₁ : ℝ) (d₁ : ℝ)).indicator 1 z.1 *
                (Ioo (c₂ : ℝ) (d₂ : ℝ)).indicator 1 z.2))) :=
          tendsto_const_nhds.mul ((tendsto_rectBump hcd₁' z.1).mul (tendsto_rectBump hcd₂' z.2))
        have heq :
            h z * ((Ioo (c₁ : ℝ) (d₁ : ℝ)).indicator 1 z.1 *
              (Ioo (c₂ : ℝ) (d₂ : ℝ)).indicator 1 z.2) =
              (Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ Ioo (c₂ : ℝ) (d₂ : ℝ)).indicator h z := by
          by_cases hz1 : z.1 ∈ Ioo (c₁ : ℝ) (d₁ : ℝ) <;>
            by_cases hz2 : z.2 ∈ Ioo (c₂ : ℝ) (d₂ : ℝ) <;>
            simp [hz1, hz2]
        exact heq ▸ hlim
    simp_rw [hseq_zero] at htend
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact (tendsto_const_nhds_iff.mp htend).symm
  -- Step 5: iterate the 1D vanishing lemma via Fubini to get `h =ᵐ[ν] 0`
  have hae_slice :
      ∀ (c₁ d₁ : ℚ), a < (c₁ : ℝ) → c₁ < d₁ → (d₁ : ℝ) < b →
        ∀ᵐ y ∂μ, ∫ x in Ioo (c₁ : ℝ) (d₁ : ℝ), h (x, y) ∂μ = 0 := by
    intro c₁ d₁ hc₁ hcd₁ hd₁
    have hslice_int : Integrable (fun y => ∫ x in Ioo (c₁ : ℝ) (d₁ : ℝ), h (x, y) ∂μ) μ := by
      have hprod_eq : (μ.restrict (Ioo (c₁ : ℝ) (d₁ : ℝ))).prod μ =
          ν.restrict (Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ univ) := by
        symm
        change (μ.prod μ).restrict (Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ univ) = _
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have : Integrable h ((μ.restrict (Ioo (c₁ : ℝ) (d₁ : ℝ))).prod μ) := by
        rw [hprod_eq]
        exact hh_int.integrableOn
      exact this.integral_prod_right
    refine ae_eq_zero_of_forall_rat_Ioo hslice_int fun c₂ d₂ hc₂ hcd₂ hd₂ => ?_
    have hswap :
        ∫ y in Ioo (c₂ : ℝ) (d₂ : ℝ), ∫ x in Ioo (c₁ : ℝ) (d₁ : ℝ), h (x, y) ∂μ ∂μ =
          ∫ z in Ioo (c₁ : ℝ) (d₁ : ℝ) ×ˢ Ioo (c₂ : ℝ) (d₂ : ℝ), h z ∂ν := by
      have h1 :
          ∫ y in Ioo (c₂ : ℝ) (d₂ : ℝ), ∫ x in Ioo (c₁ : ℝ) (d₁ : ℝ), h (x, y) ∂μ ∂μ =
            ∫ z in Ioo (c₂ : ℝ) (d₂ : ℝ) ×ˢ Ioo (c₁ : ℝ) (d₁ : ℝ), h z.swap ∂ν :=
        (setIntegral_prod (fun z : ℝ × ℝ => h z.swap)
          (s := Ioo (c₂ : ℝ) (d₂ : ℝ)) (t := Ioo (c₁ : ℝ) (d₁ : ℝ))
          hh_int.swap.integrableOn).symm
      rw [h1, setIntegral_prod_swap]
    rw [hswap]
    exact hrect c₁ d₁ c₂ d₂ hc₁ hcd₁ hd₁ hc₂ hcd₂ hd₂
  have hae_all_y :
      ∀ᵐ y ∂μ,
        Integrable (fun x => h (x, y)) μ ∧
        ∀ (c₁ d₁ : ℚ), a < (c₁ : ℝ) → c₁ < d₁ → (d₁ : ℝ) < b →
          ∫ x in Ioo (c₁ : ℝ) (d₁ : ℝ), h (x, y) ∂μ = 0 := by
    refine hh_int.prod_left_ae.and ?_
    rw [ae_all_iff]
    intro c₁
    rw [ae_all_iff]
    intro d₁
    by_cases hcond : a < (c₁ : ℝ) ∧ c₁ < d₁ ∧ (d₁ : ℝ) < b
    · filter_upwards [hae_slice c₁ d₁ hcond.1 hcond.2.1 hcond.2.2] with y hy _ _ _
      exact hy
    · filter_upwards with y h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hcond
  have hae_yx : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, h (x, y) = 0 := by
    filter_upwards [hae_all_y] with y ⟨hint_y, hrat_y⟩
    exact ae_eq_zero_of_forall_rat_Ioo hint_y hrat_y
  let h' : ℝ × ℝ → ℝ := hh_int.aestronglyMeasurable.mk h
  have hh'_eq : h =ᵐ[ν] h' := hh_int.aestronglyMeasurable.ae_eq_mk
  have hh'_meas : Measurable h' := hh_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_ae_yx : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, h' (x, y) = 0 := by
    have hsw : ∀ᵐ z ∂ν, h z.swap = h' z.swap :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hh'_eq
    have hsw_ae := Measure.ae_ae_of_ae_prod hsw
    filter_upwards [hae_yx, hsw_ae] with y hy hyeq
    filter_upwards [hy, hyeq] with x hx hxeq
    exact hxeq.symm.trans hx
  have hh'_zero_swap : ∀ᵐ z ∂ν, h' z.swap = 0 := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | h' z.swap = 0} :=
      (hh'_meas.comp measurable_swap) (measurableSet_singleton (0 : ℝ))
    exact (Measure.ae_prod_iff_ae_ae hmeas).mpr hh'_ae_yx
  have hh'_zero : ∀ᵐ z ∂ν, h' z = 0 := by
    have h1 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      hh'_zero_swap
    filter_upwards [h1] with z hz
    simpa using hz
  have hh_zero : ∀ᵐ z ∂ν, h z = 0 := by
    filter_upwards [hh'_eq, hh'_zero] with z heq hz
    exact heq.trans hz
  refine ⟨p, q, 1, 1, -c, ?_⟩
  filter_upwards [hh_zero] with z hz
  dsimp only [h] at hz
  linarith

end OMA.P_mo_330529

theorem OMA.solution : type_of% @OMA.S_mo_330529.main :=
  OMA.P_mo_330529.main_proved
