import OMAStatements.S_mo_350878
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  let G : ℂ →L[ℂ] ℂ := Complex.I • 1
  have ha : ContinuousLinearMap.adjoint G = -G := by
    unfold G
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint_one, Complex.conj_I, neg_smul]
  have he : ∀ z : ℂ, Module.End.HasEigenvalue (G + ContinuousLinearMap.adjoint G).toLinearMap z → z.im = 0 ∧ 0 ≤ z.re := by
    intro z hz
    rw [ha, add_neg_cancel] at hz
    have hs := hz.mem_spectrum
    change z ∈ spectrum ℂ (0 : Module.End ℂ ℂ) at hs
    simp at hs
    subst z
    simp
  have hn := ((h ℂ G).2 he) 1 one_pos
  rw [ha, smul_neg] at hn
  letI := NormedAlgebra.restrictScalars ℚ ℂ (ℂ →L[ℂ] ℂ)
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero, norm_one] at hn
  exact lt_irrefl _ hn
