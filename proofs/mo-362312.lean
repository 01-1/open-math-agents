import OMAStatements.S_mo_362312
import Mathlib
open Set Filter OMA.S_mo_362312
private def w (r : ℝ) := 1+r
private def v (x : ℝ) := 1+|x|
private theorem lower (x y : ℝ) : |x-y| ≤ rho v x y := by
  apply le_csInf
  · let c := fun t : ℝ => x + t*(y-x)
    refine ⟨_, c, ?_, ?_, ?_, rfl⟩
    · dsimp [c]; fun_prop
    · simp [c]
    · simp [c]
  · rintro L ⟨c,h,hx,hy,rfl⟩
    let I := Icc (0:ℝ) 1
    let g := derivWithin c I
    have hg : ContinuousOn g I := h.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hu : uIcc (0:ℝ) 1 = I := uIcc_of_le zero_le_one
    have hg' : ContinuousOn g (uIcc 0 1) := hu ▸ hg
    have he : ∫ t in (0:ℝ)..1, g t = y-x := by
      rw [← hx, ← hy]
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hu ▸ h.continuousOn) _ hg'.intervalIntegrable
      intro t ht
      simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at ht
      exact (((h.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2))).hasDerivWithinAt
    calc |x-y| = ‖∫ t in (0:ℝ)..1, g t‖ := by rw [he,Real.norm_eq_abs,abs_sub_comm]
         _ ≤ _ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
         _ ≤ _ := by
           apply intervalIntegral.integral_mono_on zero_le_one hg'.norm.intervalIntegrable
           · have hv : Continuous v := by unfold v; fun_prop
             exact ((hv.comp_continuousOn (hu ▸ h.continuousOn)).mul hg'.norm).intervalIntegrable
           · intro t ht
             exact le_mul_of_one_le_left (norm_nonneg _) (by dsimp [v]; linarith [abs_nonneg (c t)])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro H
  have hw : Continuous w := by unfold w; fun_prop
  have h := H ℝ v w w (by unfold v; fun_prop) (by intro x; dsimp [v]; linarith [abs_nonneg x]) (by
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff,or_self] at hz
    subst z
    exact ⟨hw.continuousOn,fun a _ b _ hab => by dsimp [w]; linarith, fun r hr => by dsimp [w]; linarith [show 0 ≤ r from hr]⟩) (by simp [w,v,Real.norm_eq_abs]) (by apply tendsto_atTop.2; intro b; filter_upwards [eventually_ge_atTop b] with x hx; dsimp [w]; linarith) 1 2 (by norm_num) (by norm_num) (by intro a ha; simp [w]; nlinarith) 2 0 (by norm_num) (by norm_num) id differentiable_id rfl (fun x y _ => lower x y) 0
  norm_num [fderiv_id,v] at h
