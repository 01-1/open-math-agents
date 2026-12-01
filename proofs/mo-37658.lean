import OMAStatements.S_mo_37658
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_37658
noncomputable section
private def b (y : ℝ) := max 0 (1 - |y-1|)
private lemma bc : Continuous b := by unfold b; fun_prop
private lemma bk : HasCompactSupport b := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro y hy
  change max 0 (1-|y-1|) ≠ 0 at hy
  have h : 0 < 1-|y-1| := by
    apply lt_of_not_ge
    intro hn
    exact hy (max_eq_left hn)
  change 0 ≤ y ∧ y ≤ 2
  exact ⟨by linarith [neg_le_abs (y-1)], by linarith [le_abs_self (y-1)]⟩
private def a (n : ℕ) (y : ℝ) := b y * Real.exp (-(n:ℝ)*|y-1|)
private lemma ac (n : ℕ) : Continuous (a n) := bc.mul (by fun_prop)
private lemma ak (n : ℕ) : HasCompactSupport (a n) := bk.mul_right
private lemma ab (n : ℕ) (y : ℝ) : |a n y| ≤ b y := by
  have hb : 0 ≤ b y := le_max_left _ _
  unfold a
  rw [abs_mul, abs_of_nonneg hb, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (abs_nonneg _)))
private lemma integ (f : ℝ → ℝ) (hc : Continuous f) (hk : HasCompactSupport f) (p : ℝ) : IntegrableOn (fun y => f y * Real.exp (-p*y)) (Ioi (0:ℝ)) := ((hc.mul (by fun_prop)).integrable_of_hasCompactSupport hk.mul_right).integrableOn
private lemma lab (n : ℕ) (p : ℝ) : |lap (a n) p| ≤ lap b p := by
  rw [← Real.norm_eq_abs]
  unfold lap
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((integ _ (ac n) (ak n) p).norm) (integ _ bc bk p)
  intro y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (ab n y) (Real.exp_nonneg _)
private lemma lim (p : ℝ) : Tendsto (fun n => lap (a n) p) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun y => b y * Real.exp (-p*y)) (F := fun n y => a n y * Real.exp (-p*y)) (f := fun _ => 0) (fun n => (integ _ (ac n) (ak n) p).aestronglyMeasurable) (integ _ bc bk p) (fun n => ae_of_all _ (fun y => by simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (ab n y) (Real.exp_nonneg _))) (by
    have hn : ∀ᵐ y : ℝ ∂μ, y ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := μ) (1:ℝ))
    filter_upwards [hn] with y hy
    have hp : 0 < |y-1| := abs_pos.mpr (sub_ne_zero.mpr hy)
    have ht := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hp)
    simpa [a, Function.comp_def] using (tendsto_const_nhds (x := b y)).mul ht |>.mul (tendsto_const_nhds (x := Real.exp (-p*y))))
  simpa [lap, μ] using h
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37658.main) := by
  rintro ⟨ψ, h⟩
  have hb := (h b bc bk 1 one_pos).1.norm
  have ha (n : ℕ) := h (a n) (ac n) (ak n) 1 one_pos
  have ht := tendsto_integral_of_dominated_convergence _ (fun n => (ha n).1.aestronglyMeasurable) hb (fun n => ae_of_all _ (fun p => by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ((lab n p).trans (le_abs_self _)) (norm_nonneg _))) (f := fun _ => (0:ℂ)) (ae_of_all _ (fun p => by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (lim p)).mul (tendsto_const_nhds (x := ψ (p*1)))))
  simp only [integral_zero] at ht
  have eq1 (n : ℕ) := (ha n).2
  simp only [eq1] at ht
  simp [a,b] at ht
