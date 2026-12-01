import OMAStatements.S_mo_143126
import Mathlib
open Filter MeasureTheory Set
open scoped Topology
private theorem diverge (g : ℝ → ℝ) (hg : Continuous g) (h0 : 0 < g 0) (R : ℝ) (hR : 0 < R) : Tendsto (fun t : ℝ => ∫ x in t..R, g x / x) (𝓝[>] 0) atTop := by
 let c := g 0 / 2
 have hc : 0 < c := by dsimp [c]; positivity
 have hh := (hg.tendsto 0).eventually_const_le (show c < g 0 by dsimp [c]; linarith)
 obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.mp hh
 let d := min R (e/2)
 have hd : 0 < d := lt_min hR (by linarith)
 have hdR : d ≤ R := min_le_left ..
 have hde : d < e := lt_of_le_of_lt (min_le_right ..) (by linarith)
 have intg (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (fun x => g x / x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hg.continuousOn.div continuous_id.continuousOn
  intro x hx
  exact ne_of_gt (lt_of_lt_of_le ha ((uIcc_of_le hab ▸ hx : x ∈ Icc a b).1))
 apply tendsto_atTop.2
 intro M
 filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd), (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) (Real.log d - (M - (∫ x in d..R, g x / x))/c)] with t ht htd hlog
 change 0 < t at ht
 change t < d at htd
 have nz : (0:ℝ) ∉ uIcc t d := by rw [uIcc_of_le htd.le]; simp [not_le.mpr ht]
 have cmp := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => c * (1/x)) (g := fun x => g x / x) htd.le (ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div continuous_id.continuousOn (fun x hx h => nz (h ▸ hx))))) (intg t d ht htd.le) (by
  intro x hx
  have hx0 := ht.trans_le hx.1
  have hhx : c ≤ g x := he' (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hx.2.trans_lt hde)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hhx (inv_pos.mpr hx0).le)
 rw [intervalIntegral.integral_const_mul, integral_one_div nz, Real.log_div hd.ne' ht.ne'] at cmp
 rw [← intervalIntegral.integral_add_adjacent_intervals (intg t d ht htd.le) (intg d R hd hdR)]
 have aux : (M - (∫ x in d..R, g x / x))/c ≤ Real.log d - Real.log t := by linarith
 have := (div_le_iff₀ hc).mp aux
 linarith

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
 intro α β σ L R _ hR
 let D := fun x : ℝ => 1 + x^2 * σ^2
 have hp (x : ℝ) : 0 < D x := by dsimp [D]; positivity
 have hD : Continuous D := by dsimp [D]; fun_prop
 let E := fun x : ℝ => Complex.exp (((α : ℂ) - Complex.I * x * β) / (D x : ℂ))
 have hE : Continuous E := by dsimp [E]; fun_prop (disch := intro x; exact_mod_cast (hp x).ne')
 have hpow : Continuous (fun x => D x ^ L) := hD.rpow_const (fun x => Or.inl (hp x).ne')
 have h := diverge (fun x => (E x).re / D x ^ L) ((Complex.continuous_re.comp hE).div hpow (fun x => (Real.rpow_pos_of_pos (hp x) L).ne')) (by simp [E,D,Complex.exp_ofReal_re,Real.exp_pos]) R hR
 simpa only [D,E,Complex.div_ofReal_re,div_div] using h
