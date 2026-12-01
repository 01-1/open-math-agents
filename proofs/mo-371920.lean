import OMAStatements.S_mo_371920
import Mathlib
open MeasureTheory Filter Topology
noncomputable section
private def g (t : ℝ) := Real.exp (-(t^4))
private lemma gp (t : ℝ) : 0 < g t := Real.exp_pos _
private lemma gi : Integrable g := by
  have h : Integrable (fun t : ℝ => Real.exp (-(1:ℝ)*t^2)) := integrable_exp_neg_mul_sq (by norm_num)
  apply (h.const_mul (Real.exp 1)).mono' (by unfold g; fun_prop)
  filter_upwards with t
  simp only [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (t^2-1)]
private def c := ∫ t, g t
private lemma cp : 0 < c := by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (gp t).le) gi).2
  have h : Function.support g = Set.univ := Set.eq_univ_of_forall fun t => (gp t).ne'
  rw [h]; simp
private def a (k : ℕ) : ℝ := k+1
private lemma ap (k : ℕ) : 0 < a k := by unfold a; positivity
private def F (k : ℕ) (p : ℝ × ℝ) := (a k / c) * g (a k * (p.2-p.1))
private lemma subint (b : ℝ) (hb : 0 < b) (x : ℝ) (u : ℝ → ℝ) : (∫ y, u (b*(y-x))) = b⁻¹ * ∫ t, u t := by
  calc
    _ = ∫ y, u (b*y) := integral_sub_right_eq_self (fun t => u (b*t)) x
    _ = _ := by simpa [abs_of_pos (inv_pos.mpr hb)] using Measure.integral_comp_mul_left u b
private lemma changeF (k : ℕ) (x : ℝ) (φ : ℝ → ℝ) : (∫ y, F k (x,y) * φ y) = c⁻¹ * ∫ t, g t * φ (t / a k + x) := by
  have h := subint (a k) (ap k) x (fun t => g t * φ (t / a k + x))
  simp only [mul_div_cancel_left₀ _ (ap k).ne', sub_add_cancel] at h
  simp only [F,mul_assoc,integral_const_mul,h]; field_simp [(ap k).ne',cp.ne']
private lemma mixed (k : ℕ) (x : ℝ) : deriv (fun y => deriv (fun z => Real.log (F k (z,y))) x) x = 0 := by
  have eqn (y z : ℝ) : Real.log (F k (z,y)) = Real.log (a k / c) - (a k*(y-z))^4 := by rw [F,g,Real.log_mul (div_pos (ap k) cp).ne' (Real.exp_pos _).ne',Real.log_exp]; ring
  simp only [eqn]
  have d (y : ℝ) : deriv (fun z : ℝ => Real.log (a k / c) - (a k*(y-z))^4) x = 4*(a k*(y-x))^3*a k := by
    have hd := ((hasDerivAt_const x (Real.log (a k / c))).sub ((((hasDerivAt_const x y).sub (hasDerivAt_id x)).const_mul (a k)).pow 4)).deriv
    exact hd.trans (by dsimp; ring)
  simp only [d]
  have hd := (((((hasDerivAt_id x).sub_const x).const_mul (a k)).pow 3).const_mul 4 |>.mul_const (a k)).deriv
  exact hd.trans (by simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371920.main) := by
  intro H
  have h := H F (by intro k; unfold F g; fun_prop) (by intro k p; exact mul_pos (div_pos (ap k) cp) (gp _)) (by
    intro k x
    have I := changeF k x (fun _ => 1)
    simp only [mul_one] at I
    change (∫ y, F k (x,y)) = c⁻¹ * c at I
    rw [inv_mul_cancel₀ cp.ne'] at I
    exact ⟨Integrable.of_integral_ne_zero (by rw [I]; norm_num), I⟩) (by
    intro x φ hφ hc
    have hcont := hφ.continuous
    obtain ⟨M,hM⟩ := hcont.bounded_above_of_compact_support hc
    have L : Tendsto (fun k => ∫ t, g t * φ (t / a k + x)) atTop (𝓝 (∫ t, g t * φ x)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun t => g t * M)
      · apply Eventually.of_forall; intro k; unfold g; exact (by fun_prop : Continuous (fun t => Real.exp (-(t^4)) * φ (t / a k + x))).aestronglyMeasurable
      · apply Eventually.of_forall; intro k; filter_upwards with t
        rw [norm_mul,Real.norm_eq_abs,abs_of_pos (gp t)]; exact mul_le_mul_of_nonneg_left (hM _) (gp t).le
      · exact gi.mul_const M
      · filter_upwards with t
        apply tendsto_const_nhds.mul; apply hcont.continuousAt.tendsto.comp
        have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds.div_atTop ha : Tendsto (fun k => t / a k) atTop (𝓝 0)).add_const x
    rw [integral_mul_const] at L
    change Tendsto _ _ (𝓝 (c * φ x)) at L
    simpa only [changeF, inv_mul_cancel_left₀ cp.ne'] using L.const_mul c⁻¹)
  exact (NeZero.ne (volume : Measure ℝ)) (by simpa [mixed] using h)
