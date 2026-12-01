import OMAStatements.S_mo_77167
import Mathlib

open OMA.S_mo_77167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77167.main) := by
  intro hmain
  have hhyp : ¬ ∃ (z : ℂ) (r s : ℝ), (1 : ℂ) = (r : ℂ) * z ∧ Complex.I = (s : ℂ) * z := by
    rintro ⟨z, r, s, h1, h2⟩
    have hEq : (r : ℂ) * Complex.I = (s : ℂ) := by
      calc (r : ℂ) * Complex.I = (r : ℂ) * ((s : ℂ) * z) := by rw [← h2]
        _ = (s : ℂ) * ((r : ℂ) * z) := by ring
        _ = (s : ℂ) * (1 : ℂ) := by rw [← h1]
        _ = (s : ℂ) := mul_one _
    have him := congrArg Complex.im hEq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at him
    rw [him, Complex.ofReal_zero, zero_mul] at h1
    exact one_ne_zero h1
  have hfin := hmain 0 0 0 1 Complex.I hhyp
  let S : Set (ℝ × ℝ) := {u : ℝ × ℝ |
    u.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ u.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    trigPoly 0 0 0 1 Complex.I u.1 = trigPoly 0 0 0 1 Complex.I u.2 ∧ u.1 ≠ u.2}
  have hsub : (fun t : ℝ => (t, t + Real.pi)) '' Set.Ico (0 : ℝ) Real.pi ⊆ S := by
    rintro _ ⟨t, ⟨ht0, htp⟩, rfl⟩
    refine ⟨⟨ht0, by linarith [Real.pi_pos]⟩, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · simp only [trigPoly, zero_add, zero_mul, one_mul]
      have hcos : Real.cos (2 * (t + Real.pi)) = Real.cos (2 * t) := by
        rw [mul_add, Real.cos_add_two_pi]
      have hsin : Real.sin (2 * (t + Real.pi)) = Real.sin (2 * t) := by
        rw [mul_add, Real.sin_add_two_pi]
      rw [hcos, hsin]
    · linarith [Real.pi_pos]
  have hinf_Ico : (Set.Ico (0 : ℝ) Real.pi).Infinite := Set.Ico_infinite Real.pi_pos
  have hinf_img : ((fun t : ℝ => (t, t + Real.pi)) '' Set.Ico (0 : ℝ) Real.pi).Infinite :=
    hinf_Ico.image (fun x _ y _ h => (Prod.mk.inj h).1)
  exact (hinf_img.mono hsub) hfin
