import OMAStatements.S_mo_216152

open MeasureTheory Set OMA.S_mo_216152

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let b : ℝ := a ^ (-c)
  let g (x : ℝ) : ℝ := Real.exp (-x)
  let G (x : ℝ) : ℂ := g x
  have hb : 0 < b := Real.rpow_pos_of_pos ha _
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨fun x => b * g (b * x), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [g]
    fun_prop
  · intro x _
    exact mul_nonneg hb.le (Real.exp_pos _).le
  · have h := (integrableOn_Ioi_comp_mul_left_iff g 0 hb).2
        (by simpa [g] using integrableOn_exp_neg_Ioi 0)
    exact h.const_mul b
  · rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hb, mul_zero]
    change b * (b⁻¹ • (∫ x in Ioi (0 : ℝ), g x)) = 1
    rw [show (∫ x in Ioi (0 : ℝ), g x) = 1 from integral_exp_neg_Ioi_zero,
      smul_eq_mul, mul_one, mul_inv_cancel₀ hb.ne']
  · intro s hs
    have hG : MellinConvergent G s := by
      simpa [MellinConvergent, G, g, smul_eq_mul, mul_comm] using
        Complex.GammaIntegral_convergent hs
    have h := (MellinConvergent.comp_mul_left hb).2 hG
    have hG' : mellin G s = Complex.Gamma s := by
      rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
    simp only [Complex.ofReal_mul]
    refine ⟨?_, ?_⟩
    · simpa only [G, smul_eq_mul] using (hasMellin_const_smul h (b : ℂ)).1
    · change mellin (fun x => (b : ℂ) • G (b * x)) s = _
      rw [mellin_const_smul, mellin_comp_mul_left G s hb, hG', smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
      have hfactor : (b : ℂ) * (b : ℂ) ^ (-s) = (b : ℂ) ^ (1 + -s) := by
        rw [Complex.cpow_add _ _ hbC, Complex.cpow_one]
      rw [hfactor]
      rw [show (1 : ℂ) + -s = -(s - 1) by ring]
      have hpow : (b : ℂ) ^ (-(s - 1)) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
        change ((a ^ (-c) : ℝ) : ℂ) ^ (-(s - 1)) = _
        rw [← Complex.cpow_mul_ofReal_nonneg ha.le, Complex.ofReal_neg]
        congr 1
        ring
      simpa only [Complex.cpow_one] using congrArg (fun z : ℂ => z * Complex.Gamma s) hpow
