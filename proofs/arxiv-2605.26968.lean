import OMAStatements.S_arxiv_2605_26968

-- Problem: Regularity of solutions of the Dyson equation and applications
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2605_26968.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory OMA.S_arxiv_2605_26968

noncomputable section

local instance : MeasurableSpace Real.Angle := borel _
local instance : BorelSpace Real.Angle := ⟨rfl⟩

namespace ARXIV260526968

lemma denom_pos {a : ℝ} (ha : 1 < a) (y : Real.Angle) :
    0 < a^2 + 1 - 2*a*y.cos := by
  have hc : y.cos ≤ 1 := by
    rw [← Real.Angle.cos_toReal]
    exact Real.cos_le_one _
  nlinarith only [sq_pos_of_pos (sub_pos.mpr ha),
    mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hc)]

lemma poisson_bounds {a : ℝ} (ha : 1 < a) (y : Real.Angle) :
    (a-1)/(a+1) ≤ poisson a y ∧ poisson a y ≤ (a+1)/(a-1) := by
  have hc : y.cos ≤ 1 := by
    rw [← Real.Angle.cos_toReal]
    exact Real.cos_le_one _
  have hc' : -1 ≤ y.cos := by
    rw [← Real.Angle.cos_toReal]
    exact Real.neg_one_le_cos _
  have hp : 0 < a+1 := by linarith
  have hm := sub_pos.mpr ha
  have hD := denom_pos ha y
  unfold poisson
  constructor
  · apply (div_le_div_iff₀ hp hD).2
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) hm.le)
      (show 0 ≤ 1+y.cos by linarith)]
  · apply (div_le_div_iff₀ hD hm).2
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) hp.le)
      (sub_nonneg.mpr hc)]

lemma integral_bounds (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 1 < a) (θ : Real.Angle) :
    (a-1)/(a+1) ≤ (∫ x, poisson a (θ+x) ∂μ) ∧
    (∫ x, poisson a (θ+x) ∂μ) ≤ (a+1)/(a-1) := by
  have hc : Continuous (fun x : Real.Angle => (θ+x).cos) :=
    Real.Angle.continuous_cos.comp (continuous_const.add continuous_id)
  have hcont : Continuous (fun x : Real.Angle => poisson a (θ+x)) := by
    unfold poisson
    exact continuous_const.div (continuous_const.sub (continuous_const.mul hc))
      (fun x => (denom_pos ha (θ+x)).ne')
  have hi : Integrable (fun x : Real.Angle => poisson a (θ+x)) μ := by
    apply (integrable_const ((a+1)/(a-1))).mono' hcont.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨hl, hu⟩ := poisson_bounds ha (θ+x)
    have hnonneg : 0 ≤ poisson a (θ+x) :=
      (div_nonneg (sub_nonneg.mpr ha.le) (by linarith)).trans hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hu
  constructor
  · calc
      (a-1)/(a+1) = ∫ _x : Real.Angle, (a-1)/(a+1) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi (fun x => (poisson_bounds ha (θ+x)).1)
  · calc
      _ ≤ ∫ _x : Real.Angle, (a+1)/(a-1) ∂μ :=
        integral_mono hi (integrable_const _) (fun x => (poisson_bounds ha (θ+x)).2)
      _ = _ := by simp

lemma upper_level (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    (θ : Real.Angle) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) (hlarge : 4 < s*η) :
    1+η ∈ levels μ s θ := by
  let a := Real.exp (s*(1+η)/2)
  have he : s*(1+η)/2 + 1 ≤ a := Real.add_one_le_exp _
  have ha : 1 < a := by nlinarith only [he, hs, hlarge]
  have hbase : s/2 ≤ a-1 := by nlinarith only [he, hlarge]
  have hup : (a+1)/(a-1) < 1+η := by
    apply (div_lt_iff₀ (sub_pos.mpr ha)).2
    nlinarith only [mul_le_mul_of_nonneg_right hbase hη.le, hlarge]
  exact ⟨by linarith, ((integral_bounds μ ha θ).2).trans_lt hup⟩

lemma lower_level (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    (θ : Real.Angle) {η s d : ℝ} (hη : 0 < η) (hs : 0 < s) (hlarge : 4 < s*η)
    (hd : d ∈ levels μ s θ) : 1-η ≤ d := by
  obtain ⟨hdpos, hint⟩ := hd
  by_contra! hsmall
  let a := Real.exp (s*d/2)
  have he : s*d/2 + 1 ≤ a := Real.add_one_le_exp _
  have ha : 1 < a := by nlinarith only [he, mul_pos hs hdpos]
  have hlo : (a-1)/(a+1) < d := ((integral_bounds μ ha θ).1).trans_lt hint
  have hcross := (div_lt_iff₀ (show 0 < a+1 by linarith)).1 hlo
  have hsd : 4 < s*(1-d) :=
    hlarge.trans_le (mul_le_mul_of_nonneg_left (by linarith) hs.le)
  nlinarith only [hcross, mul_lt_mul_of_pos_right hsd hdpos,
    mul_le_mul_of_nonneg_right he (show 0 ≤ 1-d by linarith)]

lemma height_bounds (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    (θ : Real.Angle) {η s : ℝ} (hη : 0 < η) (hs : 4/η < s) :
    |height μ s θ - 1| ≤ η := by
  have hlarge : 4 < s*η := (div_lt_iff₀ hη).1 hs
  have hspos : 0 < s := lt_trans (by positivity : 0 < 4/η) hs
  have hu := upper_level μ θ hη hspos hlarge
  have hb : BddBelow (levels μ s θ) := ⟨0, fun d hd => hd.1.le⟩
  have hup : height μ s θ ≤ 1+η := csInf_le hb hu
  have hlo : 1-η ≤ height μ s θ :=
    le_csInf ⟨_, hu⟩ (fun d hd => lower_level μ θ hη hspos hlarge hd)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ARXIV260526968

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_26968.main := by
  intro μ _ ε hε
  let η := min (1/2 : ℝ) (Real.pi*ε)
  have hπ := Real.pi_pos
  have hη : 0 < η := lt_min (by norm_num) (mul_pos hπ hε)
  have hηle : η ≤ Real.pi*ε := min_le_right _ _
  refine ⟨4*Real.pi/η + 1, by positivity, ?_⟩
  intro t ht x
  have hs : 4/η < t/Real.pi := by
    apply (lt_div_iff₀ hπ).2
    rw [div_mul_eq_mul_div]
    linarith
  have hb := ARXIV260526968.height_bounds μ
    (Function.invFun (physicalAngle μ (t/Real.pi)) x) hη hs
  unfold density
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 2*Real.pi by positivity)]
  apply (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).2
  nlinarith only [hb, hηle, mul_pos hπ hε]

end
