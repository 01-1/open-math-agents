import OMAStatements.S_mo_467738

open Set OMA.S_mo_467738

private theorem partialDerivative (F : ℝ × ℝ → ℝ) (D : Derivative)
    (hF : ∀ z, HasFDerivAt F (D z) z) (x t : ℝ) :
    HasDerivAt (fun s => F (s, t)) (dx D x t) x :=
  (hF (x, t)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private theorem errorEstimate (F : ℝ × ℝ → ℝ) (D : Derivative)
    (hF : ∀ z, HasFDerivAt F (D z) z) (x y t m : ℝ) (hm : 0 < m)
    (hy : F (y, t) = 0) (hb : ∀ z ∈ uIcc x y, m ≤ dx D z t) :
    |x - y| ≤ |F (x, t)| / m := by
  have hfd := fun u => partialDerivative F D hF u t
  have hc : Continuous (fun s => F (s, t)) :=
    continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
  apply (le_div_iff₀ hm).mpr
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz, hval⟩ := exists_hasDerivAt_eq_slope
      (fun s => F (s, t)) (fun s => dx D s t) hxy hc.continuousOn (fun s _ => hfd s)
    have hl := hb z (by rw [uIcc_of_le hxy.le]; exact ⟨hz.1.le, hz.2.le⟩)
    rw [hval] at hl
    have h := (le_div_iff₀ (sub_pos.mpr hxy)).mp hl
    rw [abs_of_neg (sub_neg.mpr hxy)]
    exact (by linarith : -(x - y) * m ≤ -F (x, t)) |>.trans (neg_le_abs _)
  · simp
  · obtain ⟨z, hz, hval⟩ := exists_hasDerivAt_eq_slope
      (fun s => F (s, t)) (fun s => dx D s t) hyx hc.continuousOn (fun s _ => hfd s)
    have hl := hb z (by rw [uIcc_comm, uIcc_of_le hyx.le]; exact ⟨hz.1.le, hz.2.le⟩)
    rw [hval] at hl
    have h := (le_div_iff₀ (sub_pos.mpr hyx)).mp hl
    rw [abs_of_pos (sub_pos.mpr hyx)]
    exact (by linarith : (x - y) * m ≤ F (x, t)) |>.trans (le_abs_self _)

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D x e κ hF hD hx he hn hODE
  refine ⟨?_, fun t y m hm hy hb => errorEstimate F D hF (x t) y t m hm hy hb⟩
  have hR (t : ℝ) : HasDerivAt (fun s => F (x s, s))
      (dx D (x t) t * deriv x t + dt D (x t) t) t := by
    have htraj : HasDerivAt (fun s : ℝ => (x s, s)) (deriv x t, 1) t :=
      (hx t).hasDerivAt.prodMk (hasDerivAt_id t)
    have h := (hF (x t, t)).comp_hasDerivAt (f := fun s => (x s, s)) t htraj
    have hpair : (deriv x t, (1 : ℝ)) =
        deriv x t • ((1, 0) : ℝ × ℝ) + (0, 1) := by ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm (deriv x t)] at h
    exact h
  have hprod (t : ℝ) : HasDerivAt (fun s => Real.exp (κ * s) * F (x s, s))
      (Real.exp (κ * t) * dx D (x t) t * e t) t := by
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := by
      simpa using ((hasDerivAt_id t).const_mul κ).exp
    have h := hexp.mul (hR t)
    have hval :
        Real.exp (κ * t) * κ * F (x t, t) +
          Real.exp (κ * t) * (dx D (x t) t * deriv x t + dt D (x t) t) =
        Real.exp (κ * t) * dx D (x t) t * e t := by
      rw [hODE t]
      field_simp [hn t] <;> ring
    rwa [hval] at h
  have hdx : Continuous (fun t => dx D (x t) t) :=
    (hD.comp (hx.continuous.prodMk continuous_id)).clm_apply continuous_const
  have hInt (t : ℝ) : (∫ s in 0..t, Real.exp (κ * s) * dx D (x s) s * e s) =
      Real.exp (κ * t) * F (x t, t) - F (x 0, 0) := by
    have hc : Continuous (fun s => Real.exp (κ * s) * dx D (x s) s * e s) :=
      ((continuous_const.mul continuous_id).rexp.mul hdx).mul he
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprod s) (hc.intervalIntegrable 0 t)
  intro t
  rw [hInt, show F (x 0, 0) + (Real.exp (κ * t) * F (x t, t) - F (x 0, 0)) =
    Real.exp (κ * t) * F (x t, t) by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]
