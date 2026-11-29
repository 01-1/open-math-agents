import OMAStatements.S_mo_181878

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal Nat ENNReal

namespace OMA.MO181878

private lemma hasSum_poisson_exp (r : ℝ≥0) (c : ℝ) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)! : ℝ) * Real.exp (c * n))
      (Real.exp ((r : ℝ) * (Real.exp c - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp c)).mul_left (Real.exp (-r))
  have h1 : (fun i : ℕ ↦ Real.exp (-r) * (((r : ℝ) * Real.exp c) ^ i / (i)!)) =
      fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)! : ℝ) * Real.exp (c * n) := by
    ext n
    rw [mul_pow, ← Real.exp_nat_mul]
    ring
  have h2 : Real.exp (-r) * NormedSpace.exp ((r : ℝ) * Real.exp c) =
      Real.exp ((r : ℝ) * (Real.exp c - 1)) := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring
  rwa [h1, h2] at h

private lemma integrable_exp_poisson (r : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℕ ↦ Real.exp (c * n)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := (hasSum_poisson_exp r c).summable
  refine h.congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integral_exp_poisson (r : ℝ≥0) (c : ℝ) :
    ∫ n : ℕ, Real.exp (c * n) ∂(poissonMeasure r) = Real.exp ((r : ℝ) * (Real.exp c - 1)) := by
  rw [integral_poissonMeasure' (integrable_exp_poisson r c)]
  simpa only [smul_eq_mul] using (hasSum_poisson_exp r c).tsum_eq

private lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
  have h1 : Real.exp (1 : ℝ) < 49 / 16 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma five_halves_lt_exp_one : (5 / 2 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

end OMA.MO181878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181878.main) := by
  intro hmain
  let Ω : Type := ℝ≥0 → ℕ
  let μ : Measure Ω := Measure.infinitePi (fun t : ℝ≥0 ↦ poissonMeasure t)
  let N : ℝ≥0 → Ω → ℕ := fun t ω ↦ ω t
  have hN_meas : ∀ t : ℝ≥0, Measurable (N t) := fun t ↦ measurable_pi_apply t
  have hN_law : ∀ t : ℝ≥0, μ.map (N t) = poissonMeasure (1 * t) := fun t ↦ by
    rw [one_mul]
    exact Measure.infinitePi_map_eval (fun r : ℝ≥0 ↦ poissonMeasure r) t
  have hUI := hmain Ω μ 1 zero_lt_one N hN_meas hN_law
  obtain ⟨δ, hδ_pos, hδ⟩ := hUI.unifIntegrable (show (0 : ℝ) < 1 / 2 by norm_num)
  let α₁ : ℝ := Real.exp (1 / 2 : ℝ) - 7 / 4
  let α₂ : ℝ := 5 / 2 - Real.exp 1
  have hα₁ : α₁ < 0 := sub_neg.mpr OMA.MO181878.exp_half_lt
  have hα₂ : α₂ < 0 := sub_neg.mpr OMA.MO181878.five_halves_lt_exp_one
  have htend₁ : Tendsto (fun t : ℝ ↦ Real.exp (t * α₁)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα₁ tendsto_id)
  have htend₂ : Tendsto (fun t : ℝ ↦ Real.exp (t * α₂)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα₂ tendsto_id)
  have hev₁ : ∀ᶠ t : ℝ in atTop, Real.exp (t * α₁) < δ :=
    htend₁.eventually (gt_mem_nhds hδ_pos)
  have hev₂ : ∀ᶠ t : ℝ in atTop, Real.exp (t * α₂) < 1 / 2 :=
    htend₂.eventually (gt_mem_nhds (by norm_num))
  have hev₀ : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨t₀, ht₁, ht₂, ht₀⟩ := (hev₁.and (hev₂.and hev₀)).exists
  let r : ℝ≥0 := ⟨t₀, ht₀⟩
  let A : Set ℕ := {k : ℕ | (3 / 2 : ℝ) * (r : ℝ) ≤ (k : ℝ)}
  let s : Set Ω := (N r) ⁻¹' A
  have hA_meas : MeasurableSet A := .of_discrete
  have hs_meas : MeasurableSet s := hA_meas.preimage (hN_meas r)
  have hmap : μ.map (N r) = poissonMeasure r := by
    simpa only [one_mul] using hN_law r
  have hμs_eq : μ s = poissonMeasure r A := by
    rw [← hmap, Measure.map_apply (hN_meas r) hA_meas]
  -- Bound 1: μ s ≤ ENNReal.ofReal δ
  have hprob_bound : (poissonMeasure r).real A ≤ Real.exp ((r : ℝ) * α₁) := by
    have hstep1 : Real.exp ((3 / 4 : ℝ) * (r : ℝ)) * (poissonMeasure r).real A ≤
        ∫ k : ℕ in A, Real.exp ((1 / 2 : ℝ) * (k : ℝ)) ∂(poissonMeasure r) := by
      have hconst : ∫ _k : ℕ in A, Real.exp ((3 / 4 : ℝ) * (r : ℝ)) ∂(poissonMeasure r) =
          (poissonMeasure r).real A * Real.exp ((3 / 4 : ℝ) * (r : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [mul_comm, ← hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        (OMA.MO181878.integrable_exp_poisson r (1 / 2)).integrableOn hA_meas fun k hk ↦ ?_
      apply Real.exp_le_exp.mpr
      change (3 / 2 : ℝ) * (r : ℝ) ≤ (k : ℝ) at hk
      linarith
    have hstep2 : ∫ k : ℕ in A, Real.exp ((1 / 2 : ℝ) * (k : ℝ)) ∂(poissonMeasure r) ≤
        ∫ k : ℕ, Real.exp ((1 / 2 : ℝ) * (k : ℝ)) ∂(poissonMeasure r) :=
      setIntegral_le_integral (OMA.MO181878.integrable_exp_poisson r (1 / 2))
        (Eventually.of_forall fun k ↦ (Real.exp_pos _).le)
    have hstep3 : Real.exp ((3 / 4 : ℝ) * (r : ℝ)) * (poissonMeasure r).real A ≤
        Real.exp ((r : ℝ) * (Real.exp (1 / 2 : ℝ) - 1)) := by
      linarith [hstep1, hstep2, OMA.MO181878.integral_exp_poisson r (1 / 2)]
    have hpos : 0 < Real.exp ((3 / 4 : ℝ) * (r : ℝ)) := Real.exp_pos _
    rw [← mul_le_mul_iff_right₀ hpos]
    calc Real.exp ((3 / 4 : ℝ) * (r : ℝ)) * (poissonMeasure r).real A
        ≤ Real.exp ((r : ℝ) * (Real.exp (1 / 2 : ℝ) - 1)) := hstep3
      _ = Real.exp ((3 / 4 : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * α₁) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [α₁]
          ring
  have hμs_le : μ s ≤ ENNReal.ofReal δ := by
    have ht₁' : Real.exp ((r : ℝ) * α₁) < δ := ht₁
    rw [hμs_eq, ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) A)]
    exact ENNReal.ofReal_le_ofReal (hprob_bound.trans ht₁'.le)
  have hUI_le := hδ r s hs_meas hμs_le
  -- Bound 2: lower bound on eLpNorm (s.indicator (X r)) 1 μ
  let g : ℕ → ℝ := fun k ↦ Real.exp ((k : ℝ) - (r : ℝ) * (Real.exp 1 - 1))
  have hg_eq : ∀ k : ℕ, g k = Real.exp (-((r : ℝ) * (Real.exp 1 - 1))) * Real.exp ((1 : ℝ) * (k : ℝ)) := by
    intro k
    dsimp [g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hg_int : Integrable g (poissonMeasure r) := by
    have : g = fun k : ℕ ↦ Real.exp (-((r : ℝ) * (Real.exp 1 - 1))) * Real.exp ((1 : ℝ) * (k : ℝ)) :=
      funext hg_eq
    rw [this]
    exact (OMA.MO181878.integrable_exp_poisson r 1).const_mul _
  have hg_total : ∫ k : ℕ, g k ∂(poissonMeasure r) = 1 := by
    have : g = fun k : ℕ ↦ Real.exp (-((r : ℝ) * (Real.exp 1 - 1))) * Real.exp ((1 : ℝ) * (k : ℝ)) :=
      funext hg_eq
    rw [this, integral_const_mul, OMA.MO181878.integral_exp_poisson r 1, ← Real.exp_add]
    have : -((r : ℝ) * (Real.exp 1 - 1)) + (r : ℝ) * (Real.exp 1 - 1) = 0 := by ring
    rw [this, Real.exp_zero]
  have hcompl_bound : ∫ k : ℕ in Aᶜ, g k ∂(poissonMeasure r) ≤ Real.exp ((r : ℝ) * α₂) := by
    have h1 : ∫ k : ℕ in Aᶜ, g k ∂(poissonMeasure r) ≤
        ∫ _k : ℕ in Aᶜ, Real.exp ((r : ℝ) * α₂) ∂(poissonMeasure r) := by
      refine setIntegral_mono_on hg_int.integrableOn (integrableOn_const (measure_ne_top _ _))
        hA_meas.compl fun k hk ↦ ?_
      dsimp [g, α₂]
      apply Real.exp_le_exp.mpr
      have hk' : (k : ℝ) < (3 / 2 : ℝ) * (r : ℝ) := not_le.mp hk
      linarith
    have h2 : ∫ _k : ℕ in Aᶜ, Real.exp ((r : ℝ) * α₂) ∂(poissonMeasure r) =
        (poissonMeasure r).real Aᶜ * Real.exp ((r : ℝ) * α₂) := by
      rw [setIntegral_const, smul_eq_mul]
    have h3 : (poissonMeasure r).real Aᶜ ≤ 1 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    nlinarith [Real.exp_pos ((r : ℝ) * α₂)]
  have hA_int_gt : (1 / 2 : ℝ) < ∫ k : ℕ in A, g k ∂(poissonMeasure r) := by
    have ht₂' : Real.exp ((r : ℝ) * α₂) < 1 / 2 := ht₂
    have hsplit : (∫ k : ℕ in A, g k ∂(poissonMeasure r)) +
        (∫ k : ℕ in Aᶜ, g k ∂(poissonMeasure r)) = 1 := by
      rw [integral_add_compl hA_meas hg_int, hg_total]
    linarith [ht₂', hcompl_bound, hsplit]
  -- Relate eLpNorm to the set integral on A
  have heLp_eq : eLpNorm (s.indicator (fun ω : Ω ↦
      Real.exp ((N r ω : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (Real.exp 1 - 1)))) 1 μ =
      ENNReal.ofReal (∫ k : ℕ in A, g k ∂(poissonMeasure r)) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hcomp : (fun ω : Ω ↦ ‖s.indicator (fun ω : Ω ↦
        Real.exp ((N r ω : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (Real.exp 1 - 1))) ω‖ₑ) =
        fun ω : Ω ↦ ENNReal.ofReal (A.indicator g (N r ω)) := by
      ext ω
      simp only [NNReal.coe_one, one_mul]
      by_cases hω : N r ω ∈ A
      · have hsω : ω ∈ s := hω
        rw [Set.indicator_of_mem hsω, Set.indicator_of_mem hω, Real.enorm_eq_ofReal (Real.exp_pos _).le]
      · have hsω : ω ∉ s := hω
        rw [Set.indicator_of_notMem hsω, Set.indicator_of_notMem hω, enorm_zero, ENNReal.ofReal_zero]
    rw [hcomp, ← lintegral_map (f := fun k : ℕ ↦ ENNReal.ofReal (A.indicator g k)) .of_discrete (hN_meas r), hmap]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.indicator hA_meas)
      (Eventually.of_forall fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) k)]
    rw [integral_indicator hA_meas]
  rw [heLp_eq] at hUI_le
  have hcontr : ∫ k : ℕ in A, g k ∂(poissonMeasure r) ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hUI_le
  linarith
