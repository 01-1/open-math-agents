import OMAStatements.S_mo_363035
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  let f : ℂ → ℝ := fun z => Real.sin (z.re * z.im)
  have hs : ContDiff ℝ ⊤ f := Real.contDiff_sin.comp (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff)
  obtain ⟨D,hD⟩ := h f hs ⟨1, fun z => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩
  let p : ℂ := ⟨0, D+1⟩
  have h1 := (Complex.reCLM.hasFDerivAt (x := p)).mul (Complex.imCLM.hasFDerivAt (x := p))
  have h2 := (Real.hasDerivAt_sin _).comp_hasFDerivAt p h1
  have he : fderiv ℝ f p = _ := h2.fderiv
  have hb := (fderiv ℝ f p).le_opNorm (1 : ℂ)
  have hv : fderiv ℝ f p 1 = D+1 := by rw [he]; simp [p]
  rw [hv, norm_one, mul_one, Real.norm_eq_abs] at hb
  linarith [le_abs_self (D+1), hD p]
