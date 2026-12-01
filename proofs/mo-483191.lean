import OMAStatements.S_mo_483191
import Mathlib
open MeasureTheory Set Filter FourierTransform OMA.S_mo_483191
private theorem transfer (f : ℝ → ℝ) (hf : Integrable f) (a b : ℝ) :
    (∫ u, kernel a b u * (f u : ℂ)) = ∫ t in Icc a b, 𝓕 (fun u => (f u : ℂ)) t := by
  let μ := volume.restrict (Icc a b)
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let g := fun (u t : ℝ) => (Real.fourierChar (-(u*t)) : ℂ) * (f u : ℂ)
  have hc : Continuous (fun p : ℝ × ℝ => (Real.fourierChar (-(p.1*p.2)) : ℂ)) := by fun_prop
  have h : Integrable (Function.uncurry g) (volume.prod μ) := by
    apply (hf.norm.comp_fst (ν := μ)).mono'
    · exact hc.aestronglyMeasurable.mul (hf.ofReal.aestronglyMeasurable.comp_fst)
    · filter_upwards with p
      simp [g, Function.uncurry, norm_mul, Circle.norm_coe]
  calc
    _ = ∫ u, ∫ t, g u t ∂μ := by congr 1; funext u; simp [g, kernel, μ, integral_mul_const]
    _ = _ := by
      rw [integral_integral_swap h]
      congr 1; funext t
      simp [g, Real.fourier_eq, RCLike.inner_apply, mul_comm, Circle.smul_def]
theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f hf hF
  have lim (x : ℝ) : Tendsto (fun n : ℕ => ∫ u, kernel (-(n : ℝ)) x u * (f u : ℂ)) atTop (nhds (∫ t in Iic x, 𝓕 (fun u => (f u : ℂ)) t)) := by
    simp_rw [transfer f hf]
    have U : (⋃ n : ℕ, Icc (-(n : ℝ)) x) = Iic x := by
      ext t; simp only [mem_iUnion, mem_Icc, mem_Iic]; constructor
      · rintro ⟨n, -, h⟩; exact h
      · intro h; obtain ⟨n, hn⟩ := exists_nat_ge (-t); exact ⟨n, by linarith, h⟩
    have H := tendsto_setIntegral_of_monotone (fun n : ℕ => measurableSet_Icc (a := -(n : ℝ)) (b := x)) (fun i j hij => Icc_subset_Icc (by exact neg_le_neg (Nat.cast_le.mpr hij)) le_rfl) hF.integrableOn
    rwa [U] at H
  constructor
  · intro h x; obtain ⟨r, hr, eq⟩ := h x; exact ⟨r, hr, eq ▸ lim x⟩
  · intro h x; obtain ⟨r, hr, ht⟩ := h x; exact ⟨r, hr, tendsto_nhds_unique (lim x) ht⟩
