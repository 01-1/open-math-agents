import OMAStatements.S_mo_438941
import Mathlib

open Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace

namespace MO438941Aux

lemma line (m0 m1 m2 x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ) (hM : 0 < (m0 ^ 2 + m1 ^ 2 + m2 ^ 2))
    (hd0 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y0 - x0) = ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m0)
    (hd1 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y1 - x1) = ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m1)
    (hd2 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y2 - x2) = ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m2)
    (he0 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z0 - x0) = ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m0)
    (he1 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z1 - x1) = ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m1)
    (he2 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z2 - x2) = ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m2)
    (hx2 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hy2 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1)
    (hz2 : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = 1)
    (hxy : ¬ (x0 = y0 ∧ x1 = y1 ∧ x2 = y2)) (hxz : ¬ (x0 = z0 ∧ x1 = z1 ∧ x2 = z2))
    (hyz : ¬ (y0 = z0 ∧ y1 = z1 ∧ y2 = z2)) : False := by
  have hMne : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ≠ 0 := hM.ne'
  have hAeq : ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * (2 * (x0 * m0 + x1 * m1 + x2 * m2) + ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2)) = 0 := by
    have h1 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * (2 * (x0 * m0 + x1 * m1 + x2 * m2) + ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2))) = 0 := by
      linear_combination (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ^ 2 * hy2 - (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ^ 2 * hx2
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x0 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y0 - x0) + ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m0) * hd0
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x1 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y1 - x1) + ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m1) * hd1
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x2 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (y2 - x2) + ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) * m2) * hd2
    exact (mul_eq_zero.1 h1).resolve_left hMne
  have hBeq : ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * (2 * (x0 * m0 + x1 * m1 + x2 * m2) + ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2)) = 0 := by
    have h1 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * (2 * (x0 * m0 + x1 * m1 + x2 * m2) + ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2))) = 0 := by
      linear_combination (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ^ 2 * hz2 - (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ^ 2 * hx2
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x0 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z0 - x0) + ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m0) * he0
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x1 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z1 - x1) + ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m1) * he1
        - (2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * x2 + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (z2 - x2) + ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) * m2) * he2
    exact (mul_eq_zero.1 h1).resolve_left hMne
  have hA0 : ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) ≠ 0 := by
    intro h0
    apply hxy
    rw [h0, zero_mul] at hd0 hd1 hd2
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_eq_zero.1 hd0).resolve_left hMne; linarith
    · have := (mul_eq_zero.1 hd1).resolve_left hMne; linarith
    · have := (mul_eq_zero.1 hd2).resolve_left hMne; linarith
  have hB0 : ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) ≠ 0 := by
    intro h0
    apply hxz
    rw [h0, zero_mul] at he0 he1 he2
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_eq_zero.1 he0).resolve_left hMne; linarith
    · have := (mul_eq_zero.1 he1).resolve_left hMne; linarith
    · have := (mul_eq_zero.1 he2).resolve_left hMne; linarith
  have hAv : ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) = -2 * (x0 * m0 + x1 * m1 + x2 * m2) := by
    have := (mul_eq_zero.1 hAeq).resolve_left hA0; linarith
  have hBv : ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) = -2 * (x0 * m0 + x1 * m1 + x2 * m2) := by
    have := (mul_eq_zero.1 hBeq).resolve_left hB0; linarith
  have hAB : ((y0 - x0) * m0 + (y1 - x1) * m1 + (y2 - x2) * m2) = ((z0 - x0) * m0 + (z1 - x1) * m1 + (z2 - x2) * m2) := by rw [hAv, hBv]
  apply hyz
  rw [hAB] at hd0 hd1 hd2
  refine ⟨?_, ?_, ?_⟩
  · have := mul_left_cancel₀ hMne (hd0.trans he0.symm); linarith
  · have := mul_left_cancel₀ hMne (hd1.trans he1.symm); linarith
  · have := mul_left_cancel₀ hMne (hd2.trans he2.symm); linarith

lemma coll (n0 n1 n2 d0 d1 d2 : ℝ) (hnd : n0 * d0 + n1 * d1 + n2 * d2 = 0)
    (hwd : 2 * n1 * d1 + 4 * n2 * d2 = 0) :
    ((2 * n1 * n2) ^ 2 + (-4 * n0 * n2) ^ 2 + (2 * n0 * n1) ^ 2) * d0 = (d0 * (2 * n1 * n2) + d1 * (-4 * n0 * n2) + d2 * (2 * n0 * n1)) * (2 * n1 * n2) ∧
    ((2 * n1 * n2) ^ 2 + (-4 * n0 * n2) ^ 2 + (2 * n0 * n1) ^ 2) * d1 = (d0 * (2 * n1 * n2) + d1 * (-4 * n0 * n2) + d2 * (2 * n0 * n1)) * (-4 * n0 * n2) ∧
    ((2 * n1 * n2) ^ 2 + (-4 * n0 * n2) ^ 2 + (2 * n0 * n1) ^ 2) * d2 = (d0 * (2 * n1 * n2) + d1 * (-4 * n0 * n2) + d2 * (2 * n0 * n1)) * (2 * n0 * n1) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((2 * n1) * (2 * n0 * n1) - (4 * n2) * (-4 * n0 * n2)) * hnd - (n1 * (2 * n0 * n1) - n2 * (-4 * n0 * n2)) * hwd
  · linear_combination ((4 * n2) * (2 * n1 * n2)) * hnd - (n2 * (2 * n1 * n2) - n0 * (2 * n0 * n1)) * hwd
  · linear_combination (-(2 * n1) * (2 * n1 * n2)) * hnd - (n0 * (-4 * n0 * n2) - n1 * (2 * n1 * n2)) * hwd

/-- Pure algebra: on a great circle with normal `n`, the normal derivative of
`x₀ + x₁ + x₂ + x₁² + 2 x₂²` is `n₀ + n₁ + n₂ + 2 n₁ x₁ + 4 n₂ x₂`, which vanishes at no more
than two points of the circle. -/
lemma key (n0 n1 n2 x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ)
    (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hx1 : n0 * x0 + n1 * x1 + n2 * x2 = 0) (hx2 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hx3 : n0 + n1 + n2 + 2 * n1 * x1 + 4 * n2 * x2 = 0)
    (hy1 : n0 * y0 + n1 * y1 + n2 * y2 = 0) (hy2 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1)
    (hy3 : n0 + n1 + n2 + 2 * n1 * y1 + 4 * n2 * y2 = 0)
    (hz1 : n0 * z0 + n1 * z1 + n2 * z2 = 0) (hz2 : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = 1)
    (hz3 : n0 + n1 + n2 + 2 * n1 * z1 + 4 * n2 * z2 = 0)
    (hxy : ¬ (x0 = y0 ∧ x1 = y1 ∧ x2 = y2)) (hxz : ¬ (x0 = z0 ∧ x1 = z1 ∧ x2 = z2))
    (hyz : ¬ (y0 = z0 ∧ y1 = z1 ∧ y2 = z2)) : False := by
  by_cases hm : n1 * n2 = 0 ∧ n0 * n2 = 0 ∧ n0 * n1 = 0
  · obtain ⟨h0, h1, h2⟩ := hm
    by_cases hn0 : n0 = 0
    · subst hn0
      by_cases hn1 : n1 = 0
      · subst hn1
        have hn2 : n2 ^ 2 = 1 := by linarith
        have hx2' : n2 * x2 = 0 := by linarith
        have : x2 = 0 := by
          rcases mul_eq_zero.1 hx2' with h | h
          · rw [h] at hn2; norm_num at hn2
          · exact h
        subst this
        nlinarith
      · have hn2 : n2 = 0 := (mul_eq_zero.1 h0).resolve_left hn1
        subst hn2
        have : x1 = 0 := (mul_eq_zero.1 (show n1 * x1 = 0 by linarith)).resolve_left hn1
        subst this
        exact hn1 (by linarith)
    · have hn1 : n1 = 0 := (mul_eq_zero.1 h2).resolve_left hn0
      have hn2 : n2 = 0 := (mul_eq_zero.1 h1).resolve_left hn0
      subst hn1 hn2
      exact hn0 (by linarith)
  · have hM : 0 < ((2 * n1 * n2) ^ 2 + (-4 * n0 * n2) ^ 2 + (2 * n0 * n1) ^ 2) := by
      by_contra hle
      apply hm
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * n1 * n2), sq_nonneg (-4 * n0 * n2), sq_nonneg (2 * n0 * n1)]
    obtain ⟨d0e, d1e, d2e⟩ := coll n0 n1 n2 (y0 - x0) (y1 - x1) (y2 - x2) (by linarith) (by linarith)
    obtain ⟨e0e, e1e, e2e⟩ := coll n0 n1 n2 (z0 - x0) (z1 - x1) (z2 - x2) (by linarith) (by linarith)
    exact line _ _ _ x0 x1 x2 y0 y1 y2 z0 z1 z2 hM d0e d1e d2e e0e e1e e2e hx2 hy2 hz2 hxy hxz hyz

open OMA.S_mo_438941

/-- The ambient polynomial `x₀ + x₁ + x₂ + x₁² + 2 x₂²`. -/
noncomputable def U (v : Ambient) : ℝ :=
  EuclideanSpace.proj (0 : Fin 3) v + EuclideanSpace.proj (1 : Fin 3) v +
    EuclideanSpace.proj (2 : Fin 3) v + (EuclideanSpace.proj (1 : Fin 3) v) ^ 2 +
      2 * (EuclideanSpace.proj (2 : Fin 3) v) ^ 2

lemma U_apply (v : Ambient) : U v = v 0 + v 1 + v 2 + v 1 ^ 2 + 2 * v 2 ^ 2 := rfl

lemma U_contDiff : ContDiff ℝ ∞ U := by
  unfold U
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞)
  exact (((h0.add h1).add h2).add (h1.pow 2)).add (contDiff_const.mul (h2.pow 2))

lemma hasDerivAt_trig (a b : ℝ) :
    HasDerivAt (fun t => Real.cos t * a + Real.sin t * b) b 0 :=
  (((Real.hasDerivAt_cos 0).mul_const a).add ((Real.hasDerivAt_sin 0).mul_const b)).congr_deriv
    (by simp)

end MO438941Aux

open MO438941Aux OMA.S_mo_438941 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438941.main) := by
  intro h
  set u : S2 → ℝ := fun y => U (y : Ambient) with hu
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u :=
    U_contDiff.comp_contMDiff contMDiff_coe_sphere
  obtain ⟨n, x₁, x₂, x₃, h12, h13, h23, e₁, e₂, e₃, d₁, d₂, d₃⟩ := h u hsmooth
  have hinner : ∀ a b : Ambient, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm : ∀ v : S2, (v : Ambient) 0 ^ 2 + (v : Ambient) 1 ^ 2 + (v : Ambient) 2 ^ 2 = 1 := by
    intro v
    have hv : ‖(v : Ambient)‖ = 1 := by simp
    have := real_inner_self_eq_norm_sq (v : Ambient)
    rw [hinner, hv] at this
    nlinarith
  have hderiv : ∀ (x : S2) (hx : ⟪(n : Ambient), (x : Ambient)⟫ = 0),
      normalDerivative u x n hx = (n : Ambient) 0 + (n : Ambient) 1 + (n : Ambient) 2 +
        2 * (n : Ambient) 1 * (x : Ambient) 1 + 4 * (n : Ambient) 2 * (x : Ambient) 2 := by
    intro x hx
    unfold normalDerivative
    set a0 := (x : Ambient) 0
    set a1 := (x : Ambient) 1
    set a2 := (x : Ambient) 2
    set b0 := (n : Ambient) 0
    set b1 := (n : Ambient) 1
    set b2 := (n : Ambient) 2
    have hfun : (fun t => u (normalCurve x n hx t)) = fun t =>
        (Real.cos t * a0 + Real.sin t * b0) + (Real.cos t * a1 + Real.sin t * b1) +
          (Real.cos t * a2 + Real.sin t * b2) + (Real.cos t * a1 + Real.sin t * b1) ^ 2 +
            2 * (Real.cos t * a2 + Real.sin t * b2) ^ 2 := by
      funext t
      simp only [hu, normalCurve, U_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rfl
    rw [hfun]
    have hd := (((((hasDerivAt_trig a0 b0).add (hasDerivAt_trig a1 b1)).add
      (hasDerivAt_trig a2 b2)).add ((hasDerivAt_trig a1 b1).pow 2)).add
        (((hasDerivAt_trig a2 b2).pow 2).const_mul 2))
    refine HasDerivAt.deriv (hd.congr_deriv ?_)
    simp only [Real.cos_zero, Real.sin_zero]
    norm_num
    ring
  rw [hderiv] at d₁ d₂ d₃
  rw [hinner] at e₁ e₂ e₃
  have hn := hnorm n
  have hne : ∀ y z : S2, y ≠ z →
      ¬ ((y : Ambient) 0 = (z : Ambient) 0 ∧ (y : Ambient) 1 = (z : Ambient) 1 ∧
        (y : Ambient) 2 = (z : Ambient) 2) := by
    intro y z hyz ⟨h0, h1, h2⟩
    apply hyz
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact key _ _ _ _ _ _ _ _ _ _ _ _ hn e₁ (hnorm x₁) d₁ e₂ (hnorm x₂) d₂ e₃ (hnorm x₃) d₃
    (hne _ _ h12) (hne _ _ h13) (hne _ _ h23)
