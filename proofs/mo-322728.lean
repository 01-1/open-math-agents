import OMAStatements.S_mo_322728
import Mathlib
open MeasureTheory Real OMA.S_mo_322728
noncomputable section
private lemma kernel (d : ℕ) {b : ℝ} (hb : 0 < b) : Integrable (fun x : V d => exp (-b * sqNorm x)) ∧ (∫ x : V d, exp (-b * sqNorm x)) = (√(π / b))^d := by
  have e : (fun x : V d => exp (-b * sqNorm x)) = fun x => ∏ i, exp (-b * x i ^ 2) := by
    funext x; simp only [sqNorm, Finset.mul_sum, Real.exp_sum]
  rw [e]; constructor
  · exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)
  · calc
      _ = ∏ _i : Fin d, ∫ x : ℝ, exp (-b*x^2) := integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) (fun _ x => exp (-b*x^2))
      _ = _ := by simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma dens {d : ℕ} : Integrable (density (d := d)) := by
  change Integrable (fun x : V d => _ * exp (- sqNorm x / 2))
  simpa only [div_eq_mul_inv, one_mul, neg_mul, mul_neg, mul_comm (2:ℝ)⁻¹] using ((kernel d (b := 1/2) (by norm_num)).1.const_mul ((√(2 * π))⁻¹ ^ d))
theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d hd a ha hab hm
  have hs : Continuous (sqNorm (d := d)) := by unfold sqNorm; fun_prop
  have hD : Continuous (density (d := d)) := by unfold density; fun_prop
  have pos (x : V d) : 0 ≤ density x := by unfold density; positivity
  have ia : Integrable (fun x => a x * density x) := dens.mono' (ha.mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hab x).1 (pos x))]; exact mul_le_of_le_one_left (pos x) (hab x).2)
  have gen : ∀ (f : V d → ℝ) (p : ℝ), Measurable f → (∀ x, 0 ≤ f x) → 1 < p → Integrable (fun x => f x ^ p * density x) → mass (fun x => f x * a x) ≤ (1 + mass (fun x => f x ^ p)) * mass a ^ (1 - 1/p) := by
    intro f p hf hf0 hp hi
    let T := mass a ^ (-(1/p))
    have hT : 0 < T := Real.rpow_pos_of_pos hm _
    have hpow : T ^ (1-p) = mass a ^ (1-1/p) := by dsimp [T]; rw [← Real.rpow_mul hm.le]; congr 1; field_simp; ring
    have bound (x : V d) : f x * a x * density x ≤ T * (a x * density x) + T^(1-p) * (f x ^ p * density x) := by
      by_cases h : f x ≤ T
      · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hab x).1) (pos x); nlinarith [mul_nonneg (Real.rpow_nonneg hT.le (1-p)) (mul_nonneg (Real.rpow_nonneg (hf0 x) p) (pos x))]
      · have hh := Real.rpow_le_rpow hT.le (le_of_not_ge h) (show 0 ≤ p-1 by linarith)
        have hh' := mul_le_mul_of_nonneg_left hh (hf0 x)
        have eq (y : ℝ) (hy : 0 < y) : y * y^(p-1) = y^p := by calc
          _ = y^(1:ℝ) * y^(p-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hy]; congr 1; ring
        rw [eq _ (lt_of_lt_of_le hT (le_of_not_ge h))] at hh'
        have q := mul_le_mul_of_nonneg_left hh' (Real.rpow_nonneg hT.le (1-p))
        have id : T^(1-p) * T^(p-1) = 1 := by rw [← Real.rpow_add hT]; ring_nf; simp
        have fx : f x ≤ T^(1-p) * f x ^ p := by nlinarith only [q, congrArg (fun t : ℝ => t * f x) id]
        have hx := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hf0 x) (hab x).2).trans fx) (pos x); nlinarith [mul_nonneg hT.le (mul_nonneg (hab x).1 (pos x))]
    have ii := (ia.const_mul T).add (hi.const_mul (T^(1-p)))
    have ib := ii.mono' ((hf.mul ha).mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x => by change |f x * a x * density x| ≤ _; rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hf0 x) (hab x).1) (pos x))]; exact bound x)
    have h := integral_mono ib ii bound
    simp only [Pi.add_apply, integral_add (ia.const_mul T) (hi.const_mul _), integral_const_mul] at h
    change _ ≤ T * mass a + T^(1-p) * mass (fun x => f x ^ p) at h
    have eqT : T * mass a = mass a ^ (1-1/p) := by calc
      _ = mass a^(-(1/p)) * mass a^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
    rw [eqT,hpow] at h
    rw [show (1 + mass (fun x => f x ^ p)) * mass a ^ (1 - 1 / p) = mass a ^ (1 - 1 / p) + mass a ^ (1 - 1 / p) * mass (fun x => f x ^ p) by ring]
    exact h
  refine ⟨gen, ?_⟩
  intro δ hδ hδ'
  let p := 1/(4*δ)
  have hp : 1 < p := by dsimp [p]; apply (lt_div_iff₀ (by positivity)).2; linarith
  have e : (fun x : V d => exp (δ * sqNorm x) ^ p * density x) = fun x => (√(2*π))⁻¹ ^ d * exp (-(1/4 : ℝ) * sqNorm x) := by
    funext x; rw [density, ← Real.exp_mul, mul_left_comm, ← Real.exp_add]; congr 2; dsimp [p]; field_simp; ring
  have k := kernel d (b := 1/4) (by norm_num)
  have h := gen (fun x => exp (δ * sqNorm x)) p (by fun_prop) (fun _ => (exp_pos _).le) hp (e ▸ k.1.const_mul _)
  have m : mass (fun x : V d => exp (δ * sqNorm x) ^ p) = ((√(2*π))⁻¹ * √(4*π))^d := by unfold mass; rw [e, integral_const_mul, k.2, mul_pow]; congr 3; ring
  rw [m] at h; simpa [p] using h
end
