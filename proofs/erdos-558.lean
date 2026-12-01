import OMAStatements.S_erdos_558
import Mathlib

-- adapted from `OMA.PNT.h1` in proofs/Erdos819.erdos_819.variants.erdos_freud_lower.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function

open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics

open Filter Real

theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

end PNTX_Smooth

section PNTX_Wiener

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable

    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, Set.mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq

section OMAH1

theorem exists_prime_of_theta_lt (n : ℕ) (y : ℝ)
    (h : Chebyshev.theta (n : ℝ) < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ y := by
  by_contra hne
  push Not at hne
  apply absurd h
  apply not_lt.mpr
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff' (Nat.pos_iff_ne_zero.mp hp.1.1)).1 hp.1.2
    by_contra hpn
    push Not at hpn
    have := hne p hp.2 hpn
    linarith
  · intro p _ _
    exact Real.log_natCast_nonneg p

theorem OMA.Erdos558.prime_in_eventual_interval : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (1 + δ) * (n : ℝ) := by
  intro δ hδ
  have hlo := chebyshev_asymptotic.isLittleO
  have hεpos : 0 < δ / (2 * (2 + δ)) := by positivity
  have hε2 : δ / (2 * (2 + δ)) * (2 + δ) = δ / 2 := by
    field_simp
  have hb := hlo.bound hεpos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hb
  refine ⟨⌈X⌉₊ + 1, fun n hn => ?_⟩
  apply exists_prime_of_theta_lt
  have hn' : ((⌈X⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hceil := Nat.le_ceil X
  have hnX : X ≤ (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hnn : (n : ℝ) ≤ (1 + δ) * n := by nlinarith
  have hn2 : (0 : ℝ) ≤ (1 + δ) * n := by linarith
  have h1 := hX n hnX
  have h2 := hX ((1 + δ) * n) (le_trans hnX hnn)
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at h1 h2
  rw [abs_of_nonneg hn0] at h1
  rw [abs_of_nonneg hn2] at h2
  have h1' := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  have key : δ / (2 * (2 + δ)) * ((1 + δ) * n) + δ / (2 * (2 + δ)) * n = δ / 2 * n := by
    have : δ / (2 * (2 + δ)) * ((1 + δ) * n) + δ / (2 * (2 + δ)) * n
        = (δ / (2 * (2 + δ)) * (2 + δ)) * n := by ring
    rw [this, hε2]
  have hpos : 0 < δ / 2 * n := by positivity
  linarith

end OMAH1

end PNTX_Conseq


open Filter Asymptotics OMA.S_erdos_558
open Finset
open scoped BigOperators

namespace OMA.Erdos558

private lemma forces_mono {k s t m n : ℕ} (hmn : m ≤ n) (hm : Forces k s t m) :
    Forces k s t n := by
  classical
  intro c
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨i, S, T, hdis, hs, ht, he⟩ := hm (fun a => c (Sym2.map e a))
  refine ⟨i, S.map e, T.map e, ?_, by simpa using hs, by simpa using ht, ?_⟩
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hy
    obtain rfl := e.injective heq
    exact Finset.disjoint_left.mp hdis hu hv
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact he u hu v hv

private lemma forces_exists {k s t : ℕ} (hk : 0 < k) : ∃ m, Forces k s t m := by
  classical
  let a := k * s
  let b := (k * 2 ^ a) * t
  let e : Fin a ↪ Fin (a + b) := Fin.castAddEmb b
  let f : Fin b ↪ Fin (a + b) := Fin.natAddEmb a
  refine ⟨a + b, fun c => ?_⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have pick (v : Fin b) : ∃ j : Fin k, ∃ U : Finset (Fin a),
      U.card = s ∧ ∀ u ∈ U, c s(e u, f v) = j := by
    obtain ⟨j, hj⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
      (f := fun u : Fin a => c s(e u, f v)) (n := s) (by simp [a])
    obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq hj
    exact ⟨j, U, hcard, fun u hu => (mem_filter.mp (hU hu)).2⟩
  choose j U hU hcolour using pick
  let g (v : Fin b) := (j v, U v)
  obtain ⟨p, hp⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (f := g) (n := t) (by simp [b, Fintype.card_finset])
  obtain ⟨V, hV, hcard⟩ := exists_subset_card_eq hp
  by_cases ht : t = 0
  · have hs : s ≤ a := by dsimp [a]; exact Nat.le_mul_of_pos_left s hk
    let l := (Fin.castLEEmb hs).trans e
    exact ⟨⟨0, hk⟩, (univ : Finset (Fin s)).map l, ∅, by simp, by simp, by simp [ht], by simp⟩
  · obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < V.card)
    have same {v : Fin b} (hv : v ∈ V) : g v = g v₀ :=
      (mem_filter.mp (hV hv)).2.trans (mem_filter.mp (hV hv₀)).2.symm
    refine ⟨j v₀, (U v₀).map e, V.map f, ?_, by simpa using hU v₀,
      by simpa using hcard, ?_⟩
    · rw [disjoint_left]
      intro w hw hw'
      obtain ⟨u, _, rfl⟩ := mem_map.mp hw
      obtain ⟨v, _, hv⟩ := mem_map.mp hw'
      have hh := congrArg Fin.val hv
      change a + v.val = u.val at hh
      omega
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      have he₁ : j v = j v₀ := congrArg Prod.fst (same hv)
      have he₂ : U v = U v₀ := congrArg Prod.snd (same hv)
      rw [← he₁]
      exact hcolour v u (he₂ ▸ hu)

private lemma forces_R {k s t : ℕ} (hk : 0 < k) : Forces k s t (R k s t) :=
  Nat.sInf_mem (forces_exists hk)

private lemma R_le_of_forces {k s t m : ℕ} (h : Forces k s t m) : R k s t ≤ m :=
  Nat.sInf_le h

private lemma lt_R_of_not_forces {k s t m : ℕ} (hk : 0 < k) (h : ¬ Forces k s t m) :
    m < R k s t :=
  lt_of_not_ge fun hm => h (forces_mono hm (forces_R hk))

private lemma card_common_le {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k)
    (h : ¬ HasMonoKst c s t) (i : Fin k) (T : Finset (Fin m)) (hT : T.card = t) :
    ((univ : Finset (Fin m)).filter
      (fun v => ∀ w ∈ T, v ≠ w ∧ c s(v, w) = i)).card ≤ s - 1 := by
  classical
  by_contra! hc
  let A := (univ : Finset (Fin m)).filter (fun v => ∀ w ∈ T, v ≠ w ∧ c s(v, w) = i)
  change s - 1 < A.card at hc
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (by omega : s ≤ A.card)
  apply h
  have he (v : Fin m) (hv : v ∈ S) (w : Fin m) (hw : w ∈ T) :
      v ≠ w ∧ c s(v, w) = i := (mem_filter.mp (hS hv)).2 w hw
  exact ⟨i, S, T, disjoint_left.mpr (fun _ h₁ h₂ => (he _ h₁ _ h₂).1 rfl),
    hs, hT, fun v hv w hw => (he v hv w hw).2⟩

open scoped Classical in
private lemma sum_falling_upper {α β : Type*} [Fintype β] {t b : ℕ}
    (L : Finset α) (N : α → Finset β)
    (hbound : ∀ f : Fin t ↪ β, (L.filter (fun v => ∀ j, f j ∈ N v)).card ≤ b) :
    ∑ v ∈ L, (N v).card.descFactorial t ≤ (Fintype.card β) ^ t * b := by
  classical
  let rel (v : α) (f : Fin t ↪ β) := ∀ j, f j ∈ N v
  have hleft (v : α) :
      ((univ : Finset (Fin t ↪ β)).bipartiteAbove rel v).card =
        (N v).card.descFactorial t := by
    let E : ↥((univ : Finset (Fin t ↪ β)).bipartiteAbove rel v) ≃
        (Fin t ↪ ↥(N v)) :=
      { toFun := fun f => f.val.codRestrict (↑(N v) : Set (β)) (by
          simpa only [mem_bipartiteAbove, mem_univ, true_and, rel, mem_coe] using f.property)
        invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), by
          simp only [mem_bipartiteAbove, mem_univ, true_and]
          exact fun j => (f j).property⟩
        left_inv := fun f => Subtype.ext (DFunLike.ext _ _ fun _ => rfl)
        right_inv := fun f => DFunLike.ext _ _ fun _ => rfl }
    simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin] using
      Fintype.card_congr E
  simp_rw [← hleft]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  calc
    _ ≤ ∑ _ : Fin t ↪ β, b := sum_le_sum fun f _ => hbound f
    _ = (Fintype.card β).descFactorial t * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)

private lemma sum_descFactorial_le {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k)
    (h : ¬ HasMonoKst c s t) (i : Fin k) :
    ∑ v : Fin m, (((univ.erase v).filter (fun w => c s(v, w) = i)).card).descFactorial t
      ≤ m ^ t * (s - 1) := by
  classical
  let N (v : Fin m) := (univ.erase v).filter (fun w => c s(v, w) = i)
  change ∑ v : Fin m, (N v).card.descFactorial t ≤ _
  suffices ∑ v : Fin m, (N v).card.descFactorial t ≤ (Fintype.card (Fin m)) ^ t * (s - 1) by
    simpa using this
  apply sum_falling_upper univ N
  intro f
  let T := (univ : Finset (Fin t)).map f
  have hT : T.card = t := by simp [T]
  convert card_common_le c h i T hT using 2
  ext v
  simp [N, T, and_comm, ne_comm]

private lemma bernoulli_sub (t : ℕ) {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hyx : y ≤ x) :
    x ^ t - (t : ℝ) * y * x ^ (t - 1) ≤ (x - y) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      have H := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hyx)
      simp only [Nat.add_sub_cancel, Nat.cast_succ] at H ⊢
      simp only [pow_succ] at H ⊢
      nlinarith [show 0 ≤ ((t : ℝ) + 1) * y ^ 2 * x ^ t by positivity]

private lemma no_mono_upper {m k s t : ℕ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t)
    (c : Sym2 (Fin m) → Fin k) (h : ¬ HasMonoKst c s t) :
    (m : ℝ) ≤ (s - 1 : ℕ) * (k : ℝ) ^ t + t * (1 + (k : ℝ) * (t - 1 : ℕ)) := by
  classical
  let N (v : Fin m) (i : Fin k) := (univ.erase v).filter (fun w => c s(v, w) = i)
  let d (p : Fin m × Fin k) := ((N p.1 p.2).card + 1 - t : ℕ)
  have hdegree (v : Fin m) : ∑ i, (N v i).card = m - 1 := by
    simpa [N] using
      (sum_card_fiberwise_eq_card_filter (univ.erase v) (univ : Finset (Fin k))
        (fun w => c s(v, w)))
  have hsumnat : ∑ p : Fin m × Fin k, (N p.1 p.2).card = m * (m - 1) := by
    rw [← univ_product_univ, sum_product]
    simp [hdegree]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let a : ℝ := 1 + (k : ℝ) * (t - 1 : ℕ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  by_cases hma : (m : ℝ) ≤ a
  · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hs' : 0 ≤ ((s - 1 : ℕ) : ℝ) * (k : ℝ) ^ t := by positivity
    dsimp [a] at *
    nlinarith
  have hdiff (p : Fin m × Fin k) :
      ((N p.1 p.2).card : ℝ) - (t - 1 : ℕ) ≤ (d p : ℝ) := by
    have hp : (N p.1 p.2).card ≤ d p + (t - 1) := by dsimp [d]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hp)
  have hsum : (m : ℝ) * ((m : ℝ) - a) ≤ ∑ p : Fin m × Fin k, (d p : ℝ) := by
    have H := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin m × Fin k))) => hdiff p
    rw [sum_sub_distrib, ← Nat.cast_sum, hsumnat] at H
    push_cast [Nat.sub_add_cancel (show 1 ≤ m by omega)] at H
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at H
    rw [show (m : ℝ) * ((m : ℝ) - a) = (m : ℝ) * ((m : ℝ) - 1) -
      (m : ℝ) * k * (t - 1 : ℕ) by unfold a; ring]
    exact H
  have hsumPow : ∑ p : Fin m × Fin k, (d p : ℝ) ^ t ≤
      (k : ℝ) * ((m : ℝ) ^ t * (s - 1 : ℕ)) := by
    exact_mod_cast (calc
      (∑ p : Fin m × Fin k, d p ^ t) ≤
          ∑ p : Fin m × Fin k, (N p.1 p.2).card.descFactorial t :=
        sum_le_sum fun p _ => Nat.pow_sub_le_descFactorial _ _
      _ = ∑ i : Fin k, ∑ v : Fin m, (N v i).card.descFactorial t := by
        rw [← univ_product_univ, sum_product, sum_comm]
      _ ≤ ∑ _ : Fin k, m ^ t * (s - 1) := sum_le_sum fun i _ =>
        sum_descFactorial_le c h i
      _ = k * (m ^ t * (s - 1)) := by simp)
  have hmk : 0 < (m : ℝ) * k := mul_pos hm' hk'
  have hw : ∑ _ : Fin m × Fin k, (1 / ((m : ℝ) * k)) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact mul_one_div_cancel hmk.ne'
  have H := Real.pow_arith_mean_le_arith_mean_pow
    (univ : Finset (Fin m × Fin k)) (fun _ => 1 / ((m : ℝ) * k))
    (fun p => (d p : ℝ)) (fun _ _ => by positivity) hw (fun _ _ => by positivity) t
  simp_rw [one_div_mul_eq_div, ← sum_div] at H
  have H1 : (((m : ℝ) - a) / k) ^ t ≤ (∑ p : Fin m × Fin k, (d p : ℝ) ^ t) /
      ((m : ℝ) * k) := by
    apply le_trans (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (le_of_not_ge hma)) hk'.le) ?_ t) H
    apply (le_div_iff₀ hmk).2
    calc
      _ = (m : ℝ) * ((m : ℝ) - a) := by field_simp
      _ ≤ _ := hsum
  have H2 : ((m : ℝ) - a) ^ t ≤ (m : ℝ) ^ (t - 1) * (s - 1 : ℕ) * (k : ℝ) ^ t := by
    apply (div_le_iff₀ (pow_pos hk' t)).mp
    rw [← div_pow]
    refine H1.trans ((div_le_iff₀ hmk).2 (hsumPow.trans ?_))
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [pow_succ]
    ring_nf
    exact le_rfl
  have H3 := (bernoulli_sub t hm'.le ha (le_of_not_ge hma)).trans H2
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ (m : ℝ) u] at H3
  have hpower : 0 < (m : ℝ) ^ u := pow_pos hm' _
  change (m : ℝ) ≤ (s - 1 : ℕ) * (k : ℝ) ^ (u + 1) + (↑(u + 1) : ℝ) * a
  apply (le_of_mul_le_mul_right ?_ hpower)
  convert (sub_le_iff_le_add.mp H3) using 1 <;> (try simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]) <;> ring

private lemma R_upper {k s t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    R k s t ≤ (s - 1) * k ^ t + t * (1 + k * (t - 1)) + 1 := by
  apply R_le_of_forces
  intro c
  by_contra h
  have H := no_mono_upper (Nat.succ_pos _) hk ht c h
  push_cast at H
  linarith

private lemma pow_mean_le {α : Type*} [Fintype α] {m : ℕ} (hm : 0 < m)
    (hc : Fintype.card α = m) (z : α → ℝ) (hz : ∀ i, 0 ≤ z i) (t : ℕ) :
    ((∑ i, z i) / m) ^ t ≤ (∑ i, z i ^ t) / m := by
  have H := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset α)
    (fun _ => 1 / (m : ℝ)) z (fun _ _ => by positivity)
    (by
      simp only [sum_const, card_univ, hc, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity))
    (fun i _ => hz i) t
  simpa only [one_div_mul_eq_div, ← sum_div] using H

private lemma cube_sum_bound {α : Type*} [Fintype α] {z D : ℕ} (hz : 0 < z)
    (hc : Fintype.card α = z ^ 3) (c : α → ℕ)
    (h : ∑ v, (c v).descFactorial 3 ≤ D ^ 3) :
    ∑ v, (c v : ℝ) ≤ (z : ℝ) ^ 2 * D + 2 * (z : ℝ) ^ 3 := by
  classical
  let d (v : α) := c v - 2
  have hd (v : α) : (c v : ℝ) ≤ (d v : ℝ) + 2 := by
    exact_mod_cast (show c v ≤ d v + 2 by dsimp [d]; omega)
  have hsum : ∑ v, (d v : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := by
    exact_mod_cast (le_trans (sum_le_sum fun v (_ : v ∈ (univ : Finset α)) =>
      (show d v ^ 3 ≤ (c v).descFactorial 3 by
        simpa [d, show c v + 1 - 3 = c v - 2 by omega] using
          (Nat.pow_sub_le_descFactorial (c v) 3))) h)
  have hp : 0 < (z : ℝ) := by exact_mod_cast hz
  have hmean := pow_mean_le (pow_pos hz 3) hc (fun v => (d v : ℝ)) (fun _ => by positivity) 3
  push_cast at hmean
  have hupper : ((∑ v, (d v : ℝ)) / (z : ℝ) ^ 3) ^ 3 ≤ ((D : ℝ) / z) ^ 3 := by
    rw [div_pow (D : ℝ)]
    exact hmean.trans (div_le_div_of_nonneg_right hsum (by positivity))
  have hsmall := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hupper
  have hsum' : ∑ v, (d v : ℝ) ≤ (z : ℝ) ^ 2 * D := by
    apply ((div_le_iff₀ (by positivity : 0 < (z : ℝ) ^ 3)).mp hsmall).trans
    apply le_of_eq
    field_simp
  calc
    _ ≤ ∑ v, ((d v : ℝ) + 2) := sum_le_sum fun v _ => hd v
    _ = (∑ v, (d v : ℝ)) + 2 * (z : ℝ) ^ 3 := by
      simp [sum_add_distrib, hc, nsmul_eq_mul, mul_comm]
    _ ≤ _ := add_le_add_left hsum' _

set_option maxHeartbeats 1500000 in
private lemma degree_cube_bound {z k : ℕ} (hz : 0 < z) (c : Sym2 (Fin (z ^ 3)) → Fin k)
    (h : ¬ HasMonoKst c 3 3) (i : Fin k) :
    ∑ v : Fin (z ^ 3), (((univ.erase v).filter (fun w => c s(v, w) = i)).card : ℝ)
      ≤ (z : ℝ) ^ 3 * ((z : ℝ) + 1) ^ 2 := by
  classical
  let m := z ^ 3
  let N (v : Fin m) := (univ.erase v).filter (fun w => c s(v, w) = i)
  let d (v : Fin m) : ℝ := (N v).card
  let C (x y : Fin m) := if x = y then 0 else (N x ∩ N y).card
  have symm (x y : Fin m) : x ∈ N y ↔ y ∈ N x := by
    simp only [N, mem_filter, mem_erase, mem_univ, and_true]
    rw [ne_comm, Sym2.eq_swap]
  have hfall (x : Fin m) : ∑ y : Fin m, (C x y).descFactorial 3 ≤ (N x).card ^ 3 := by
    let M (y : Fin m) : Finset ↥(N x) :=
      if x = y then ∅ else univ.filter (fun w => w.val ∈ N y)
    have he (y : Fin m) : (M y).card = C x y := by
      by_cases he : x = y
      · simp [M, C, he]
      · simp only [M, C, if_neg he]
        apply card_bij (fun w _ => w.val)
        · intro a ha
          exact mem_inter.mpr ⟨a.property, (mem_filter.mp ha).2⟩
        · exact fun a _ b _ eq => Subtype.ext eq
        · intro w hw
          exact ⟨⟨w, (mem_inter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hw).2⟩, rfl⟩
    have hB (f : Fin 3 ↪ ↥(N x)) :
        ((univ : Finset (Fin m)).filter (fun y => ∀ j, f j ∈ M y)).card ≤ 1 := by
      let g := f.trans (Function.Embedding.subtype _)
      let T := (univ : Finset (Fin 3)).map g
      have hT : T.card = 3 := by simp [T]
      let L := (univ : Finset (Fin m)).filter (fun y => ∀ j, f j ∈ M y)
      let V := (univ : Finset (Fin m)).filter (fun v => ∀ w ∈ T, v ≠ w ∧ c s(v, w) = i)
      have hV : V.card ≤ 3 - 1 := card_common_le c h i T hT
      have memV (y : Fin m) (hy : ∀ j, (f j).val ∈ N y) : y ∈ V := by
        simp only [V, mem_filter, mem_univ, true_and]
        intro w hw
        obtain ⟨j, _, rfl⟩ := mem_map.mp hw
        change y ≠ (f j).val ∧ c s(y, (f j).val) = i
        have hh := hy j
        simpa only [N, mem_filter, mem_erase, mem_univ, and_true, ne_comm] using hh
      have hxV : x ∈ V := memV x (fun j => (f j).property)
      have hL : L ⊆ V.erase x := by
        intro y hy
        have hy' := (mem_filter.mp hy).2
        have hne : x ≠ y := fun hh => by simpa [M, hh] using hy' 0
        refine mem_erase.mpr ⟨hne.symm, memV y (fun j => ?_)⟩
        have hj : f j ∈ (univ : Finset ↥(N x)).filter (fun w => w.val ∈ N y) := by
          simpa only [M, if_neg hne] using hy' j
        exact (mem_filter.mp hj).2
      exact (card_le_card hL).trans (by rw [card_erase_of_mem hxV]; omega)
    have H := sum_falling_upper (t := 3) (b := 1) univ M (by
      intro f
      convert hB f using 2
      ext y
      simp)
    simpa only [he, Fintype.card_coe, mul_one] using H
  have hrow (x : Fin m) : ∑ y : Fin m, (C x y : ℝ) ≤ (z : ℝ) ^ 2 * d x + 2 * (z : ℝ) ^ 3 :=
    cube_sum_bound hz (Fintype.card_fin m) (C x) (hfall x)
  have hcount (x : Fin m) : ∑ y : Fin m, (C x y : ℝ) + d x = ∑ w ∈ N x, d w := by
    have hraw : ∑ y : Fin m, ((N x ∩ N y).card : ℝ) = ∑ w ∈ N x, d w := by
      let rel (y w : Fin m) := w ∈ N y
      have hy (y : Fin m) : (N x).bipartiteAbove rel y = N x ∩ N y := by ext w; simp [rel]
      have hw (w : Fin m) : (univ : Finset (Fin m)).bipartiteBelow rel w = N w := by
        ext y; simpa [rel] using symm w y
      have H := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
        (s := (univ : Finset (Fin m))) (t := N x)
      simp_rw [hy, hw] at H
      change (∑ y : Fin m, ((N x ∩ N y).card : ℝ)) = ∑ w ∈ N x, ((N w).card : ℝ)
      exact_mod_cast H
    rw [← hraw]
    rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add
      (f := fun y => ((N x ∩ N y).card : ℝ)) _ (mem_univ x)]
    simp only [C, if_pos rfl, Nat.cast_zero, add_zero, inter_self, d]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [if_neg (mem_erase.mp hy).1.symm]
  have hswap : (∑ x : Fin m, ∑ w ∈ N x, d w) = ∑ w : Fin m, d w ^ 2 := by
    let rel (x w : Fin m) := w ∈ N x
    have hi (x : Fin m) : (univ : Finset (Fin m)).bipartiteAbove rel x = N x := by ext w; simp [rel]
    have hj (w : Fin m) : (univ : Finset (Fin m)).bipartiteBelow rel w = N w := by
      ext x; simpa [rel] using symm w x
    have H := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow rel
      (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin m))) (fun _ w => d w)
    simpa only [hi, hj, sum_const, nsmul_eq_mul, pow_two, d] using H
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin m))) =>
    add_le_add_left (hrow x) (d x)
  simp_rw [hcount] at hsum
  rw [hswap] at hsum
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hm : 0 < m := pow_pos hz _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmz : (m : ℝ) = (z : ℝ) ^ 3 := by simp [m]
  let D : ℝ := (∑ v : Fin m, d v) / (m : ℝ)
  have hD : D ^ 2 ≤ ((z : ℝ) ^ 2 + 1) * D + 2 * (z : ℝ) ^ 3 := by
    apply (pow_mean_le hm (Fintype.card_fin m) d (fun _ => by dsimp [d]; positivity) 2).trans
    apply (div_le_iff₀ hm').mpr
    refine hsum.trans_eq ?_
    unfold D
    field_simp
    ring
  have hD' : D ≤ ((z : ℝ) + 1) ^ 2 := by
    by_contra! hn
    have h1 : (z : ℝ) ^ 2 ≤ D := by nlinarith
    have h2 : 2 * (z : ℝ) < D - ((z : ℝ) ^ 2 + 1) := by nlinarith
    have H := mul_lt_mul_of_pos_left h2 (show 0 < D by nlinarith)
    have H' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (z : ℝ))
    nlinarith
  exact hmz ▸ (div_le_iff₀ hm').mp hD' |>.trans_eq (mul_comm _ _)

private lemma R_upper_three {k : ℕ} (hk : 0 < k) : R k 3 3 ≤ (k + 4) ^ 3 := by
  classical
  let z := k + 4
  let m := z ^ 3
  apply R_le_of_forces
  intro c
  by_contra h
  have hdegree (v : Fin m) :
      ∑ i : Fin k, (((univ.erase v).filter (fun w => c s(v, w) = i)).card : ℝ) =
        (m : ℝ) - 1 := by
    have hh : ∑ i : Fin k, ((univ.erase v).filter (fun w => c s(v, w) = i)).card = m - 1 := by
      simpa using sum_card_fiberwise_eq_card_filter (univ.erase v)
        (univ : Finset (Fin k)) (fun w => c s(v, w))
    rw [← Nat.cast_sum, hh, Nat.cast_sub (show 1 ≤ m from Nat.succ_le_of_lt (pow_pos (by dsimp [z]; positivity) _)), Nat.cast_one]
  have H := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin k))) =>
    degree_cube_bound (z := z) (by dsimp [z]; positivity) c h i
  have H' : (∑ v : Fin m, ∑ i : Fin k,
      (((univ.erase v).filter (fun w => c s(v, w) = i)).card : ℝ))
        ≤ (k : ℝ) * ((z : ℝ) ^ 3 * ((z : ℝ) + 1) ^ 2) := by
    rw [sum_comm]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using H
  simp only [hdegree, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H'
  have hm : (m : ℝ) = (z : ℝ) ^ 3 := by simp [m]
  have hcontra : (m : ℝ) - 1 ≤ (k : ℝ) * ((z : ℝ) + 1) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by rw [hm]; positivity)
    rw [← hm] at H'
    simpa only [mul_left_comm] using H'
  rw [hm] at hcontra
  dsimp [z] at hcontra
  push_cast at hcontra
  nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ k by positivity]

private lemma lower_of_colouring {α β : Type*} [Fintype α] [Fintype β] {k s t : ℕ}
    (hk : 0 < k) (hspos : 0 < s) (htpos : 0 < t) (hβ : Fintype.card β ≤ k)
    (d : α → α → β) (hcomm : ∀ x y, d x y = d y x)
    (hfree : ∀ (f : Fin s ↪ α) (g : Fin t ↪ α) (i : β),
      ¬ ∀ u v, d (f u) (g v) = i) :
    Fintype.card α < R k s t := by
  classical
  apply lt_R_of_not_forces hk
  intro h
  let e := (Fintype.equivFin α).symm
  let q : β ↪ Fin k := (Fintype.equivFin β).toEmbedding.trans (Fin.castLEEmb hβ)
  let c : Sym2 (Fin (Fintype.card α)) → Fin k :=
    Sym2.lift ⟨fun x y => q (d (e x) (e y)), fun x y => congrArg q (hcomm _ _)⟩
  obtain ⟨i, S, T, _, hs, ht, H⟩ := h c
  let f := (S.orderEmbOfFin hs).toEmbedding.trans e.toEmbedding
  let g := (T.orderEmbOfFin ht).toEmbedding.trans e.toEmbedding
  let u₀ : Fin s := ⟨0, hspos⟩
  let v₀ : Fin t := ⟨0, htpos⟩
  have hf (u : Fin s) (v : Fin t) : q (d (f u) (g v)) = i :=
    H _ (S.orderEmbOfFin_mem hs u) _ (T.orderEmbOfFin_mem ht v)
  exact hfree f g (d (f u₀) (g v₀)) (fun u v => q.injective ((hf u v).trans (hf u₀ v₀).symm))

private def affineColour {F : Type*} [Field F] (u v : F × F) : F :=
  u.2 + v.2 - u.1 * v.1

private lemma affineColour_comm {F : Type*} [Field F] (u v : F × F) :
    affineColour u v = affineColour v u := by simp [affineColour, add_comm, mul_comm]

private lemma affineColour_no_rectangle {F : Type*} [Field F] {a b x y : F × F}
    (hab : a ≠ b) (hxy : x ≠ y) {i : F}
    (hax : affineColour a x = i) (hay : affineColour a y = i)
    (hbx : affineColour b x = i) (hby : affineColour b y = i) : False := by
  simp only [affineColour] at *
  have h : (a.1 - b.1) * (x.1 - y.1) = 0 := by linear_combination -hax + hay + hbx - hby
  rcases mul_eq_zero.mp h with ha | hx
  · have he := sub_eq_zero.mp ha
    exact hab (Prod.ext he (by rw [he] at hax; linear_combination hax - hbx))
  · have he := sub_eq_zero.mp hx
    exact hxy (Prod.ext he (by rw [he] at hax; linear_combination hax - hay))

private lemma affine_lower {p k s t : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (hs : 2 ≤ s) (ht : 2 ≤ t) : p ^ 2 < R k s t := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hk : 0 < k := hp.pos.trans_le hpk
  have h := lower_of_colouring hk (Nat.zero_lt_of_lt hs) (Nat.zero_lt_of_lt ht) (β := ZMod p) (by simpa using hpk)
    affineColour affineColour_comm (s := s) (t := t) ?_
  · simpa [pow_two, ZMod.card] using h
  · intro f g i H
    let u : Fin s := ⟨0, by omega⟩
    let v : Fin s := ⟨1, by omega⟩
    let a : Fin t := ⟨0, by omega⟩
    let b : Fin t := ⟨1, by omega⟩
    exact affineColour_no_rectangle
      (fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (f.injective h)))
      (fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (g.injective h)))
      (H u a) (H u b) (H v a) (H v b)

private lemma star_lower {p k s : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (hs : 2 ≤ s) : p < R k s 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hk : 0 < k := hp.pos.trans_le hpk
  have h := lower_of_colouring hk (Nat.zero_lt_of_lt hs) (by decide : 0 < 1) (α := ZMod p) (β := ZMod p) (by simpa using hpk)
    (· + ·) add_comm (s := s) (t := 1) ?_
  · simpa [ZMod.card] using h
  · intro f g i H
    let u : Fin s := ⟨0, by omega⟩
    let v : Fin s := ⟨1, by omega⟩
    have he := add_right_cancel ((H u 0).trans (H v 0).symm)
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (f.injective he))

private def ProductFiberBound (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ (a : Fin d → Fin d → K) (b : Fin d → K),
    (∀ j, Function.Injective (fun i => a i j)) →
    ∀ {s : ℕ} (x : Fin s ↪ (Fin d → K)),
      (∀ u i, ∏ j, (x u j - a i j) = b i) → s ≤ d.factorial

private lemma valuation_product_integral {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (a : Fin d → Fin d → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    (z : Fin d → L) (V : ValuationSubring L)
    (hK : ∀ c, algebraMap K L c ∈ V)
    (hV : ∀ i, ∏ j, (z j - algebraMap K L (a i j)) ∈ V) :
    ∀ j, z j ∈ V := by
  classical
  intro j₀
  by_contra hj₀
  let f (i j : Fin d) := z j - algebraMap K L (a i j)
  have hx (i : Fin d) : f i j₀ ∉ V := by
    intro h
    apply hj₀
    convert V.toSubring.add_mem h (hK (a i j₀)) using 1
    simp [f]
  have hit (i : Fin d) : ∃ j, f i j ∈ V.nonunits := by
    by_contra! h
    have hne (j) : f i j ≠ 0 := fun he => h j (he ▸ V.nonunits.zero_mem)
    have hInv (j) : (f i j)⁻¹ ∈ V := by
      by_contra hn
      exact h j (V.mem_nonunits_iff_or.2 (Or.inr hn))
    have hlt : V.valuation ((f i j₀)⁻¹) < 1 :=
      V.mem_nonunits_iff.1 (V.inv_mem_nonunits_iff.2 (Or.inr (hx i)))
    have hprod : (∏ j, f i j)⁻¹ ∈ V.nonunits := by
      rw [← Finset.prod_inv_distrib, V.mem_nonunits_iff, map_prod]
      rw [← prod_erase_mul _ _ (mem_univ j₀)]
      have hle : ∏ j ∈ univ.erase j₀, V.valuation ((f i j)⁻¹) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => zero_le) (fun j _ => (V.valuation_le_one_iff _).2 (hInv j))
      exact (mul_le_mul_of_nonneg_right hle (zero_le)).trans_lt (by simpa using hlt)
    exact (V.inv_mem_nonunits_iff.1 hprod).elim
      (fun eq => (Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)) eq) (fun hn => hn (hV i))
  choose g hg using hit
  have hg' (i : Fin d) : g i ≠ j₀ := by
    intro he
    exact hx i (V.nonunits_subset (he ▸ hg i))
  have hinj : Function.Injective g := by
    intro i i' he
    by_contra hi
    have hmem := V.nonunits.sub_mem (hg i) (he.symm ▸ hg i')
    have hm : algebraMap K L (a i' (g i) - a i (g i)) ∈ V.nonunits := by
      convert hmem using 1
      simp only [f, map_sub]
      ring
    rcases V.mem_nonunits_iff_or.1 hm with h | h
    · exact (sub_ne_zero.mpr ((ha (g i)).ne (Ne.symm hi))) ((algebraMap K L).injective (by simpa using h))
    · exact h (by simpa only [map_inv₀] using hK ((a i' (g i) - a i (g i))⁻¹))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) j₀
  exact hg' i hi

private noncomputable def productPoly {K : Type*} [Field K] {d : ℕ} (a : Fin d → Fin d → K) (i : Fin d) :
    MvPolynomial (Fin d) K :=
  ∏ j, (MvPolynomial.X j - MvPolynomial.C (a i j))

set_option maxHeartbeats 500000 in
private lemma productPoly_integral {K : Type*} [Field K] {d : ℕ}
    (a : Fin d → Fin d → K) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Algebra.IsIntegral (Algebra.adjoin K (Set.range (productPoly a))) (MvPolynomial (Fin d) K) := by
  classical
  let P := MvPolynomial (Fin d) K
  let B := Algebra.adjoin K (Set.range (productPoly a))
  let L := FractionRing P
  let R : Subring L := ((⊤ : Subring B).map (algebraMap B L))
  let I := integralClosure R L
  have htake (z : P) : algebraMap P L z ∈ I := by
    change algebraMap P L z ∈ I.toSubring
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := I.toSubring)]
    simp only [Subring.mem_iInf]
    intro ⟨V, hV⟩
    have hR : R ≤ V.toSubring := le_trans (fun x hx => show IsIntegral R x from
      ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.monic_X_sub_C _, by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        exact sub_self _⟩) hV
    have hB (u : B) : algebraMap B L u ∈ V := hR ⟨u, trivial, rfl⟩
    have hK (c : K) : algebraMap K L c ∈ V := by
      rw [IsScalarTower.algebraMap_apply K B L]
      exact hB _
    have hX : ∀ j, algebraMap P L (MvPolynomial.X j) ∈ V := by
      apply valuation_product_integral a ha _ V hK
      intro i
      have hi := hB ⟨productPoly a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
      have he : algebraMap B L (⟨productPoly a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
          = ∏ j, (algebraMap P L (MvPolynomial.X j) - algebraMap K L (a i j)) := by
        rw [IsScalarTower.algebraMap_apply B P L]
        simp only [Subalgebra.algebraMap_def, productPoly, map_prod, map_sub]
        rfl
      exact he ▸ hi
    induction z using MvPolynomial.induction_on with
    | C x => exact hK x
    | add p q hp hq => simpa only [map_add] using V.toSubring.add_mem hp hq
    | mul_X p j hp => simpa only [map_mul] using V.toSubring.mul_mem hp (hX j)
  have inj : Function.Injective (algebraMap P L) := IsFractionRing.injective P L
  have injB : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B P L]
    exact inj.comp Subtype.val_injective
  let he : B ≃+* R := RingEquiv.ofBijective ((algebraMap B L).codRestrict R fun x => ⟨x, trivial, rfl⟩)
    ⟨fun x y h => injB (congrArg Subtype.val h), fun ⟨_, x, _, hx⟩ =>
      ⟨x, Subtype.ext hx⟩⟩
  constructor
  intro z
  obtain ⟨q, hq, hz⟩ := show IsIntegral R (algebraMap P L z) from htake z
  refine ⟨q.map he.symm, hq.map _, ?_⟩
  apply inj
  rw [map_zero, Polynomial.eval₂_map]
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_mul, map_pow]
  have hmm : (algebraMap P L).comp ((algebraMap B P).comp he.symm.toRingHom) =
      algebraMap R L := by
    ext x
    change algebraMap P L (algebraMap B P (he.symm x)) = x.val
    rw [← IsScalarTower.algebraMap_apply B P L]
    change (he (he.symm x)).val = x.val
    exact congrArg Subtype.val (he.apply_symm_apply x)

  rw [← hz, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply sum_congr rfl
  intro n hn
  congr 1
  exact DFunLike.congr_fun hmm (q.coeff n)



open MvPolynomial in
set_option maxHeartbeats 1000000 in
private lemma zero_productFiber_finrank {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (a : Fin d → Fin d → K) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Module.Finite K (MvPolynomial (Fin d) K ⧸ Ideal.span (Set.range (productPoly a))) ∧
    Module.finrank K (MvPolynomial (Fin d) K ⧸ Ideal.span (Set.range (productPoly a)))
      ≤ d.factorial := by
  classical
  let P := MvPolynomial (Fin d) K
  let I : Ideal P := Ideal.span (Set.range (productPoly a))
  let Q := P ⧸ I
  let mk : P →ₐ[K] Q := Ideal.Quotient.mkₐ K I
  let pt (σ : Equiv.Perm (Fin d)) (j : Fin d) := a (σ j) j
  have pt_zero (σ : Equiv.Perm (Fin d)) (i : Fin d) :
      aeval (pt σ) (productPoly a i) = 0 := by
    simp only [productPoly, map_prod, map_sub, aeval_X, aeval_C]
    apply Finset.prod_eq_zero (mem_univ (σ.symm i))
    simp [pt]
  have all_pts {x : Fin d → K} (hx : ∀ i, aeval x (productPoly a i) = 0) :
      ∃ σ : Equiv.Perm (Fin d), pt σ = x := by
    have hroot (i : Fin d) : ∃ j, x j = a i j := by
      simpa [productPoly, map_prod, prod_eq_zero_iff, sub_eq_zero] using hx i
    choose g hg using hroot
    have hginj : Function.Injective g := by
      intro i i' he
      apply ha (g i)
      change a i (g i) = a i' (g i)
      exact (hg i).symm.trans (by simpa only [he] using hg i')
    let e := Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩
    refine ⟨e.symm, funext fun j => ?_⟩
    change a (e.symm j) j = x j
    simpa only [show g (e.symm j) = j from e.apply_symm_apply j] using (hg (e.symm j)).symm
  let G (σ : Equiv.Perm (Fin d)) : P :=
    ∏ j, ∏ i ∈ univ.erase (σ j), (X j - C (a i j))
  have hG (σ : Equiv.Perm (Fin d)) : aeval (pt σ) (G σ) ≠ 0 := by
    simp only [G, map_prod, map_sub, aeval_X, aeval_C, prod_ne_zero_iff]
    intro j _ i hi
    exact sub_ne_zero.mpr ((ha j).ne (mem_erase.mp hi).1.symm)
  have htop : I ⊔ Ideal.span (Set.range G) = ⊤ := by
    by_contra h
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x, hxe⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
    have hroot (i : Fin d) : aeval x (productPoly a i) = 0 :=
      (mem_vanishingIdeal_singleton_iff x _).mp (hxe ▸
        hIJ ((le_sup_left : I ≤ _ ) (Ideal.subset_span (Set.mem_range_self i))))
    obtain ⟨σ, rfl⟩ := all_pts hroot
    exact hG σ ((mem_vanishingIdeal_singleton_iff _ _).mp (hxe ▸
      hIJ ((le_sup_right : Ideal.span (Set.range G) ≤ _) (Ideal.subset_span (Set.mem_range_self σ)))))
  have coord (σ : Equiv.Perm (Fin d)) (j : Fin d) :
      mk (G σ) * mk (X j - C (pt σ j)) = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hi : productPoly a (σ j) ∣ G σ * (X j - C (pt σ j)) := by
      unfold productPoly
      rw [← prod_erase_mul _ _ (mem_univ j)]
      apply mul_dvd_mul_right
      unfold G
      rw [← prod_erase_mul _ _ (mem_univ j)]
      have H : ∏ l ∈ univ.erase j, (X l - C (a (σ j) l)) ∣
          ∏ l ∈ univ.erase j, ∏ i ∈ univ.erase (σ l), (X l - C (a i l)) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro l hl
        exact Finset.dvd_prod_of_mem _ (mem_erase.mpr
          ⟨σ.injective.ne ((mem_erase.mp hl).1.symm), mem_univ _⟩)
      exact H.trans (dvd_mul_right _ _)
    obtain ⟨r, hr⟩ := hi
    rw [hr, mul_comm]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self _))
  have mul_G (σ : Equiv.Perm (Fin d)) (p : P) :
      mk (G σ) * mk p = mk (G σ) * algebraMap K Q (aeval (pt σ) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact congrArg (fun x => mk (G σ) * x) (mk.commutes c)
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | mul_X p j hp =>
      have hcoord : mk (G σ) * mk (X j) = mk (G σ) * algebraMap K Q (pt σ j) := by
        have H := coord σ j
        rw [map_sub, mul_sub, sub_eq_zero] at H
        exact H
      simp only [map_mul, aeval_X]
      calc
        _ = (mk (G σ) * mk (X j)) * mk p := by ring
        _ = (mk (G σ) * mk p) * algebraMap K Q (pt σ j) := by rw [hcoord]; ring
        _ = _ := by rw [hp]; ring
  have mem_I (p : P) (hp : ∀ σ, aeval (pt σ) p = 0) : p ∈ I := by
    let J : Ideal P := I.colon ({p} : Set P)
    have hI : I ≤ J := by
      intro x hx
      exact (Submodule.mem_colon_singleton).2 (by rw [smul_eq_mul, mul_comm]; exact I.mul_mem_left _ hx)
    have hG' : Ideal.span (Set.range G) ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      apply Submodule.mem_colon_singleton.mpr
      rw [smul_eq_mul]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change mk (G σ * p) = 0
      rw [map_mul, mul_G, hp, map_zero, mul_zero]
    have hJ : J = ⊤ := top_unique (htop ▸ sup_le hI hG')
    have h1 : (1 : P) ∈ J := hJ ▸ Submodule.mem_top
    simpa [smul_eq_mul] using Submodule.mem_colon_singleton.mp h1
  let evals : P →ₐ[K] (Equiv.Perm (Fin d) → K) := AlgHom.pi (fun σ => aeval (pt σ))
  let E : Q →ₐ[K] (Equiv.Perm (Fin d) → K) :=
    Ideal.Quotient.liftₐ I evals (by
      intro p hp
      ext σ
      change aeval (pt σ) p = 0
      exact (Ideal.span_le (I := RingHom.ker (aeval (pt σ)).toRingHom)).mpr
        (by rintro _ ⟨i, rfl⟩; exact pt_zero σ i) hp)
  have hE : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).mpr
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact mem_I p (fun σ => congrFun hq σ)
  have hfin := LinearMap.finrank_le_finrank_of_injective (f := E.toLinearMap) hE
  exact ⟨Module.Finite.of_injective E.toLinearMap hE, by
    simpa [Module.finrank_pi, Fintype.card_perm] using hfin⟩


open scoped TensorProduct

set_option synthInstance.maxHeartbeats 100000 in
private lemma rank_le_specialized_rank {B P : Type*} [CommRing B] [IsDomain B]
    [CommRing P] [Algebra B P] [Module.Finite B P] (p : Ideal B) [p.IsPrime] :
    Module.finrank B P ≤ Module.finrank p.ResidueField (p.Fiber P) := by
  let T := Localization.AtPrime p
  let S := T ⊗[B] P
  let k := p.ResidueField
  have hbase : Module.finrank T S = Module.finrank B P :=
    (TensorProduct.isBaseChange B P T).finrank_eq
  let A : Submodule T S := ⊤
  have hfg : A.FG := Module.Finite.fg_top
  have h₁ : Module.finrank T S ≤ A.spanFinrank := by
    exact Cardinal.toNat_le_toNat (Submodule.rank_le_spanRank (R := T) (M := S))
      (Submodule.spanRank_finite_iff_fg.mpr hfg)
  let E : k ⊗[T] A ≃ₗ[k] p.Fiber P :=
    ((Submodule.topEquiv : A ≃ₗ[T] S).baseChange T k _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B T k k P)
  have h₂ : Module.finrank k (k ⊗[T] A) = A.spanFinrank := by
    rw [Module.finrank_eq_spanFinrank_of_free]
    exact TensorProduct.spanFinrank_top_eq_of_residueField A hfg
  exact hbase.ge.trans (h₁.trans (h₂.symm.trans E.finrank_eq).le)

private lemma productPoly_independent {K : Type} [Field K] {d : ℕ}
    (a : Fin d → Fin d → K) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    AlgebraicIndependent K (productPoly a) := by
  classical
  have : Algebra.IsIntegral (Algebra.adjoin K (Set.range (productPoly a))) (MvPolynomial (Fin d) K) :=
    productPoly_integral a ha
  obtain ⟨A, hA, hAb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range (productPoly a))
  choose g hg using fun x : A => hA x.property
  have hg' : Function.Injective g := fun x y h => Subtype.ext ((hg x).symm.trans ((congrArg _ h).trans (hg y)))
  letI : Fintype A := Fintype.ofInjective g hg'
  have hcard : Fintype.card A = Fintype.card (Fin d) := by
    have h := hAb.cardinalMk_eq_trdeg.trans (IsTranscendenceBasis.mvPolynomial (Fin d) K).cardinalMk_eq_trdeg.symm
    simpa using congrArg Cardinal.toNat h
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg', hcard⟩)
  have hfun : productPoly a = fun i => (e.symm i).val := by
    funext i
    simpa only [show g (e.symm i) = i from e.apply_symm_apply i] using hg (e.symm i)
  rw [hfun]
  exact hAb.1.comp e.symm e.symm.injective

set_option synthInstance.maxHeartbeats 70000 in
set_option maxHeartbeats 700000 in
private lemma rank_le_quotient_finrank {K B P : Type} [Field K] [CommRing B] [IsDomain B]
    [CommRing P] [Algebra K B] [Algebra B P] [Algebra K P] [IsScalarTower K B P]
    [Module.Finite B P] (ε : B →ₐ[K] K) (I : Ideal P) [Module.Finite K (P ⧸ I)]
    (hI : I ≤ (RingHom.ker ε.toRingHom).map (algebraMap B P)) :
    Module.finrank B P ≤ Module.finrank K (P ⧸ I) := by
  classical
  have hε : Function.Surjective ε := fun c => ⟨algebraMap K B c, by simp⟩
  let p := RingHom.ker ε.toRingHom
  letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective ε.toRingHom hε
  let k := p.ResidueField
  let S := p.Fiber P
  letI : Algebra K k := ((algebraMap B k).comp (algebraMap K B)).toAlgebra
  letI : IsScalarTower K B k := IsScalarTower.of_algebraMap_eq' (R := K) (S := B) (A := k) rfl
  letI : Module K k := (inferInstance : Algebra K k).toModule
  let : SMulCommClass B K k := ⟨fun r t x => by simp only [Algebra.smul_def]; ring⟩
  let : Algebra K S := Algebra.TensorProduct.leftAlgebra
  let : IsScalarTower K k S := ⟨fun r t x => by
    change (r • t) • x = r • (t • x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp only [TensorProduct.smul_tmul', smul_assoc]
    | add y z hy hz => simp only [smul_add, hy, hz]⟩
  have htmul (b : B) : (1 : k) ⊗ₜ[B] (algebraMap B P b) = (algebraMap B k b) ⊗ₜ[B] (1 : P) :=
    (Algebra.TensorProduct.algebraMap_apply' (A := k) (B := P) b).symm.trans
      (Algebra.TensorProduct.algebraMap_apply (A := k) (B := P) b)
  have hmap : Function.Surjective (algebraMap K k) := by
    intro x
    obtain ⟨b, hb⟩ := p.algebraMap_residueField_surjective x
    refine ⟨ε b, ?_⟩
    change algebraMap B k (algebraMap K B (ε b)) = x
    rw [← hb]
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    apply Ideal.algebraMap_residueField_eq_zero.mpr
    change ε (algebraMap K B (ε b) - b) = 0
    simp
  let f : P →ₐ[K] S :=
    { __ := (Algebra.TensorProduct.includeRight (R := B) (A := k) (B := P)).toRingHom
      commutes' := by
        intro c
        change (1 : k) ⊗ₜ[B] (algebraMap K P c) = (algebraMap B k (algebraMap K B c)) ⊗ₜ[B] (1 : P)
        rw [IsScalarTower.algebraMap_apply K B P]
        exact htmul _ }
  have f_surj : Function.Surjective f :=
    TensorProduct.mk_surjective B P k p.algebraMap_residueField_surjective
  have hker : I ≤ RingHom.ker f.toRingHom := by
    refine hI.trans ((Ideal.map_le_iff_le_comap).2 ?_)
    intro b hb
    change (1 : k) ⊗ₜ[B] (algebraMap B P b) = 0
    rw [htmul, Ideal.algebraMap_residueField_eq_zero.mpr hb, TensorProduct.zero_tmul]
  let F : (P ⧸ I) →ₐ[K] S := Ideal.Quotient.liftₐ I f (fun _ hx => hker hx)
  have hF : Function.Surjective F := fun x => by
    obtain ⟨y, hy⟩ := f_surj x
    exact ⟨Ideal.Quotient.mk I y, hy⟩
  have hdim : Module.finrank K S ≤ Module.finrank K (P ⧸ I) :=
    LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap) hF
  let e : K ≃ₗ[K] k := LinearEquiv.ofBijective (Algebra.linearMap K k)
    ⟨(algebraMap K k).injective, hmap⟩
  have hk : Module.finrank K k = 1 := e.finrank_eq.symm.trans (Module.finrank_self K)
  have hf : Module.finrank k S = Module.finrank K S := by
    simpa only [hk, one_mul] using Module.finrank_mul_finrank K k S
  exact (rank_le_specialized_rank (P := P) p).trans (hf ▸ hdim)

open MvPolynomial in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
private lemma productPoly_rank {K : Type} [Field K] [IsAlgClosed K] {d : ℕ}
    (a : Fin d → Fin d → K) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Module.finrank (Algebra.adjoin K (Set.range (productPoly a))) (MvPolynomial (Fin d) K)
      ≤ d.factorial := by
  classical
  let P := MvPolynomial (Fin d) K
  let B := Algebra.adjoin K (Set.range (productPoly a))
  let I : Ideal P := Ideal.span (Set.range (productPoly a))
  have : Algebra.IsIntegral B P := productPoly_integral a ha
  have : Algebra.FiniteType B P := .of_restrictScalars_finiteType K B P
  have : Module.Finite B P := Algebra.IsIntegral.finite
  let ε : B →ₐ[K] K := (aeval (fun j => a j j)).comp B.val
  let : Module.Finite K (P ⧸ I) := (zero_productFiber_finrank a ha).1
  apply (rank_le_quotient_finrank ε I ?_).trans (zero_productFiber_finrank a ha).2
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let b : B := ⟨productPoly a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine Ideal.mem_map_of_mem (algebraMap B P) (show b ∈ RingHom.ker ε.toRingHom from ?_)
  change aeval (fun j => a j j) (productPoly a i) = 0
  simp only [productPoly, map_prod, map_sub, aeval_X, aeval_C]
  exact Finset.prod_eq_zero (mem_univ i) (sub_self _)


open MvPolynomial in
private lemma polynomial_interpolation {K : Type} [Field K] {d s : ℕ}
    (x : Fin s ↪ (Fin d → K)) (y : Fin s → K) :
    ∃ p : MvPolynomial (Fin d) K, ∀ u, aeval (x u) p = y u := by
  classical
  have he {u v : Fin s} (h : u ≠ v) : ∃ j, x u j ≠ x v j := by
    by_contra! hn
    exact h (x.injective (funext hn))
  let Q (u v : Fin s) : MvPolynomial (Fin d) K :=
    if h : u = v then 1 else
      let j := (he h).choose
      C ((x u j - x v j)⁻¹) * (X j - C (x v j))
  have qu (u v : Fin s) : aeval (x u) (Q u v) = 1 := by
    by_cases h : u = v
    · simp [Q, h]
    · simp only [Q, dif_neg h, map_mul, aeval_C, map_sub, aeval_X, Algebra.algebraMap_self,
        RingHom.id_apply]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (he h).choose_spec)
  have qv {u v : Fin s} (h : u ≠ v) : aeval (x v) (Q u v) = 0 := by simp [Q, h]
  let D (u : Fin s) := ∏ v ∈ univ.erase u, Q u v
  refine ⟨∑ u, C (y u) * D u, fun u => ?_⟩
  simp only [map_sum, map_mul, aeval_C, D, map_prod, Algebra.algebraMap_self, RingHom.id_apply]
  rw [sum_eq_single u]
  · simp [qu]
  · intro v _ hv
    rw [prod_eq_zero (mem_erase.mpr ⟨hv.symm, mem_univ _⟩) (qv hv), mul_zero]
  · simp

private lemma natDegree_minpoly_le_rank {B P : Type} [CommRing B] [IsDomain B]
    [CommRing P] [IsDomain P] [Algebra B P] [FaithfulSMul B P] [IsIntegrallyClosed B]
    [Module.Finite B P] (z : P) :
    (minpoly B z).natDegree ≤ Module.finrank B P := by
  let F := FractionRing B
  let L := FractionRing P
  have hBL : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B P L]
    exact (IsFractionRing.injective P L).comp (FaithfulSMul.algebraMap_injective B P)
  let : Algebra F L := (IsFractionRing.lift hBL : F →+* L).toAlgebra
  let : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq (R := B) (S := F) (A := L)
    (fun b => (IsFractionRing.lift_algebraMap (K := F) hBL b).symm)
  let bc := Algebra.IsAlgebraic.isBaseChange_of_isFractionRing B P F L
  let : Module.Finite F L := Module.Finite.of_surjective bc.equiv.toLinearMap bc.equiv.surjective
  rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective B F),
    ← minpoly.isIntegrallyClosed_eq_field_fractions F L (Algebra.IsIntegral.isIntegral z),
    ← IsFractionRing.finrank_eq B F P L]
  exact minpoly.natDegree_le (A := F) (algebraMap P L z)

open MvPolynomial in
set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 400000 in
private lemma productFiberBound_closed (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) :
    ProductFiberBound K d := by
  classical
  intro a b ha s x hx
  let P := MvPolynomial (Fin d) K
  let B := Algebra.adjoin K (Set.range (productPoly a))
  have : Algebra.IsIntegral B P := productPoly_integral a ha
  have : Algebra.FiniteType B P := .of_restrictScalars_finiteType K B P
  have : Module.Finite B P := Algebra.IsIntegral.finite
  let e : P ≃ₐ[K] B := (productPoly_independent a ha).aevalEquiv
  let : UniqueFactorizationMonoid B :=
    e.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid (inferInstanceAs (UniqueFactorizationMonoid P))
  let tag : Fin s ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  obtain ⟨z, hz⟩ := polynomial_interpolation x tag
  let q := minpoly B z
  have hzint : IsIntegral B z := Algebra.IsIntegral.isIntegral z
  have hq : q.Monic := minpoly.monic hzint
  have hdeg : q.natDegree ≤ d.factorial :=
    (natDegree_minpoly_le_rank z).trans (productPoly_rank a ha)
  let ε : B →ₐ[K] K := (aeval b).comp e.symm.toAlgHom
  have hε (u : Fin s) : ε = (aeval (x u)).comp B.val := by
    apply AlgHom.adjoin_ext
    rintro _ ⟨i, rfl⟩
    let f : B := ⟨productPoly a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
    have hf : e (X i) = f := by
      apply Subtype.ext
      change algebraMap B P (e (X i)) = productPoly a i
      unfold e
      rw [AlgebraicIndependent.algebraMap_aevalEquiv, aeval_X]
    change aeval b (e.symm f) = aeval (x u) (productPoly a i)
    rw [← hf, e.symm_apply_apply, aeval_X]
    simpa only [productPoly, map_prod, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] using (hx u i).symm
  let p : Polynomial K := q.map ε.toRingHom
  have hp : p.Monic := hq.map _
  have hroots (u : Fin s) : tag u ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp.ne_zero]
    change p.eval (tag u) = 0
    rw [← congrFun (Polynomial.coe_aeval_eq_eval (tag u)) p, ← hz u]
    have heq : (algebraMap K K).comp ε.toRingHom =
        (aeval (x u)).toRingHom.comp (algebraMap B P) := by rw [hε]; ext; rfl
    have he := Polynomial.map_aeval_eq_aeval_map heq q z
    rw [minpoly.aeval, map_zero] at he
    exact he.symm
  calc
    s = Fintype.card (Fin s) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card ↥p.roots.toFinset :=
      Fintype.card_le_of_injective (fun u => ⟨tag u, hroots u⟩)
        (fun _ _ h => tag.injective (congrArg Subtype.val h))
    _ ≤ p.natDegree := by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    _ ≤ d.factorial := by simpa only [p, hq.natDegree_map] using hdeg

private lemma productFiberBound_all (K : Type) [Field K] (d : ℕ) :
    ProductFiberBound K d := by
  intro a b ha s x hx
  let L := AlgebraicClosure K
  let e : K →+* L := algebraMap K L
  let z : Fin s ↪ (Fin d → L) := ⟨fun u j => e (x u j), fun u v h =>
    x.injective (funext fun j => e.injective (congrFun h j))⟩
  apply productFiberBound_closed L d (fun i j => e (a i j)) (fun i => e (b i))
    (fun j => e.injective.comp (ha j)) z
  intro u i
  change ∏ j, (e (x u j) - e (a i j)) = e (b i)
  simpa only [map_prod, map_sub] using congrArg e (hx u i)

private lemma productFiberBound_two (K : Type*) [Field K] : ProductFiberBound K 2 := by
  classical
  intro a b ha s x hx
  let A := a 0 0 - a 1 0
  let B := a 0 1 - a 1 1
  let C := b 1 - b 0 + a 0 0 * a 0 1 - a 1 0 * a 1 1
  have hA : A ≠ 0 := sub_ne_zero.mpr fun h => (by decide : (0 : Fin 2) ≠ 1) (ha 0 h)
  have hB : B ≠ 0 := sub_ne_zero.mpr fun h => (by decide : (0 : Fin 2) ≠ 1) (ha 1 h)
  have eqn (u : Fin s) : A * x u 1 + B * x u 0 = C := by
    have h₀ := hx u 0
    have h₁ := hx u 1
    simp only [Fin.prod_univ_two] at h₀ h₁
    dsimp [A, B, C]
    linear_combination h₁ - h₀
  have hl (u : Fin s) : x u 1 = (C - B * x u 0) / A := by
    apply (eq_div_iff hA).2
    linear_combination eqn u
  let Q := C / A - a 0 1
  let L := -(B / A)
  have hL : L ≠ 0 := neg_ne_zero.mpr (div_ne_zero hB hA)
  let J := Q - a 0 0 * L
  let M := -(a 0 0 * Q) - b 0
  have root (u : Fin s) : L * (x u 0) ^ 2 + J * x u 0 + M = 0 := by
    have h := hx u 0
    simp only [Fin.prod_univ_two, hl u, sub_div, mul_div_assoc] at h
    dsimp [J, L, M, Q]
    linear_combination h
  have hinj : Function.Injective (fun u : Fin s => x u 0) := by
    intro u v h
    change x u 0 = x v 0 at h
    apply x.injective
    funext j
    fin_cases j
    · exact h
    · change x u 1 = x v 1
      rw [hl, hl, h]
  by_contra! hs
  change 2 < s at hs
  let u : Fin s := ⟨0, by omega⟩
  let v : Fin s := ⟨1, by omega⟩
  let w : Fin s := ⟨2, by omega⟩
  have diff (u v : Fin s) (hne : u ≠ v) : L * (x u 0 + x v 0) + J = 0 := by
    have he : (x u 0 - x v 0) * (L * (x u 0 + x v 0) + J) = 0 := by
      linear_combination root u - root v
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hinj.ne hne))
  have H := diff u v (fun e => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e))
  have H' := diff u w (fun e => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val e))
  have he : L * x v 0 = L * x w 0 := by linear_combination H - H'
  exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (hinj (mul_left_cancel₀ hL he)))

private lemma norm_frobenius_product (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) (z : GaloisField p d) :
    algebraMap (ZMod p) (GaloisField p d) (Algebra.norm (ZMod p) z) =
      ∏ j : Fin d, z ^ (p ^ j.val) := by
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card p d hd,
    Nat.card_eq_fintype_card, ZMod.card, ← Nat.geomSum_eq (Fact.out : p.Prime).one_lt,
    ← Fin.sum_univ_eq_sum_range, Finset.prod_pow_eq_pow_sum]

private lemma norm_no_rectangle {p d s : ℕ} [Fact p.Prime] (hd : d ≠ 0)
    (hbound : ProductFiberBound (GaloisField p d) d) (hs : d.factorial < s)
    (x : Fin s ↪ (GaloisField p d × (ZMod p)ˣ))
    (v : Fin (d + 1) ↪ (GaloisField p d × (ZMod p)ˣ)) (i : (ZMod p)ˣ)
    (h : ∀ u j, Algebra.norm (ZMod p) ((x u).1 + (v j).1) =
      (i : ZMod p) * (x u).2.val * (v j).2.val) : False := by
  classical
  let F := ZMod p
  let K := GaloisField p d
  let N : K →* F := Algebra.norm F
  let j₀ : Fin (d + 1) := 0
  let u₀ : Fin s := ⟨0, by omega⟩
  have normalized (u : Fin s) (j : Fin (d + 1)) :
      N ((x u).1 + (v j).1) = i.val * (x u).2.val * (v j).2.val := h u j
  have hv : Function.Injective (fun j => (v j).1) := by
    intro j k hjk
    apply v.injective
    refine Prod.ext hjk (Units.ext ?_)
    have he := (normalized u₀ j).symm.trans
      ((congrArg (fun z => N ((x u₀).1 + z)) hjk).trans (normalized u₀ k))
    exact mul_left_cancel₀ (mul_ne_zero i.ne_zero (x u₀).2.ne_zero) he
  have hx : Function.Injective (fun u => (x u).1) := by
    intro u w huw
    apply x.injective
    refine Prod.ext huw (Units.ext ?_)
    have he := (normalized u j₀).symm.trans
      ((congrArg (fun z => N (z + (v j₀).1)) huw).trans (normalized w j₀))
    exact mul_left_cancel₀ i.ne_zero (mul_right_cancel₀ (v j₀).2.ne_zero he)
  let U (u : Fin s) := (x u).1 + (v j₀).1
  let D (j : Fin d) := (v j.succ).1 - (v j₀).1
  have hU (u) : U u ≠ 0 := by
    apply (Algebra.norm_ne_zero_iff (R := F)).mp
    rw [show N (U u) = _ from normalized u j₀]
    exact mul_ne_zero (mul_ne_zero i.ne_zero (x u).2.ne_zero) (v j₀).2.ne_zero
  have hD (j) : D j ≠ 0 := sub_ne_zero.mpr fun he => Fin.succ_ne_zero j (hv he)
  have hND (j) : N (D j) ≠ 0 := (Algebra.norm_ne_zero_iff (R := F)).mpr (hD j)
  let Y (u : Fin s) := (U u)⁻¹
  let A (j : Fin d) := (D j)⁻¹
  let b (j : Fin d) := (v j.succ).2.val / ((v j₀).2.val * N (D j))
  have hnorm (u : Fin s) (j : Fin d) : N (Y u + A j) = b j := by
    have he : (Y u + A j) * (U u * D j) = (x u).1 + (v j.succ).1 := by
      dsimp [Y, A]
      rw [add_mul, ← mul_assoc, inv_mul_cancel₀ (hU u), one_mul,
        mul_left_comm, inv_mul_cancel₀ (hD j), mul_one]
      dsimp [U, D]
      ring
    apply (eq_div_iff (mul_ne_zero (v j₀).2.ne_zero (hND j))).2
    have H := congrArg N he
    rw [map_mul, map_mul, normalized u j₀, normalized u j.succ] at H
    apply mul_left_cancel₀ (mul_ne_zero i.ne_zero (x u).2.ne_zero)
    linear_combination H
  let z : Fin s ↪ (Fin d → K) :=
    ⟨fun u j => (Y u) ^ (p ^ j.val), fun u w he => by
      have hh := congrFun he (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d)
      simp only [pow_zero, pow_one] at hh
      exact hx (add_right_cancel (inv_injective hh))⟩
  let a (j l : Fin d) := - ((A j) ^ (p ^ l.val))
  have ha (l : Fin d) : Function.Injective (fun j => a j l) := by
    intro j k he
    apply Fin.succ_injective d
    apply hv
    apply sub_left_injective (b := (v j₀).1)
    apply inv_injective
    exact ((frobenius K p).injective.iterate l.val) (by
      simpa only [iterate_frobenius] using neg_inj.mp he)
  have hprod (u j) : ∏ l, (z u l - a j l) = algebraMap F K (b j) := by
    rw [← hnorm u j, norm_frobenius_product p d hd]
    apply prod_congr rfl
    intro l _
    change Y u ^ (p ^ l.val) - -(A j ^ (p ^ l.val)) = (Y u + A j) ^ (p ^ l.val)
    rw [sub_neg_eq_add, add_pow_char_pow]
  exact hs.not_ge (hbound a (fun j => algebraMap F K (b j)) ha z hprod)

private lemma norm_lower {p r d s k : ℕ} [Fact p.Prime] (hr : r.Prime)
    (hd : d ≠ 0) (hs : d.factorial < s) (h₂ : 2 ≤ s)
    (hbound : ProductFiberBound (GaloisField p d) d)
    (hpr : p - 1 ≤ r ^ 2) (hk : p - 1 + r ≤ k) :
    p ^ d * (p - 1) < R k s (d + 1) := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let K := GaloisField p d
  let F := ZMod p
  let G := ZMod r
  let : Fintype K := Fintype.ofFinite K
  have hsize : Fintype.card Fˣ ≤ Fintype.card (G × G) := by
    simpa only [F, G, ZMod.card_units, Fintype.card_prod, ZMod.card, pow_two] using hpr
  let e : Fˣ ↪ G × G := (Fintype.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb hsize).trans (Fintype.equivFin _).symm.toEmbedding)
  let c (a b : K × Fˣ) : Fˣ ⊕ G :=
    if h : a.1 + b.1 = 0 then Sum.inr (affineColour (e a.2) (e b.2))
    else Sum.inl (Units.mk0 (Algebra.norm F (a.1 + b.1))
      ((Algebra.norm_ne_zero_iff (R := F)).mpr h) / (a.2 * b.2))
  have hc (a b) : c a b = c b a := by
    unfold c
    simp only [add_comm a.1 b.1, mul_comm a.2 b.2, affineColour_comm (e a.2) (e b.2)]
  have hcard : Fintype.card (Fˣ ⊕ G) ≤ k := by
    simpa only [Fintype.card_sum, F, G, ZMod.card_units, ZMod.card] using hk
  have hk' : 0 < k := hr.pos.trans_le (by omega)
  have H := lower_of_colouring hk' (by omega : 0 < s) (Nat.succ_pos d) hcard c hc ?_
  · have hK : Fintype.card K = p ^ d := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p d hd
    simpa only [Fintype.card_prod, hK, F, ZMod.card_units] using H
  · intro x y i hi
    cases i with
    | inl i =>
      apply norm_no_rectangle hd hbound hs x y i
      intro u v
      specialize hi u v
      unfold c at hi
      split at hi
      · contradiction
      · rename_i hn
        have he := div_eq_iff_eq_mul.mp (Sum.inl.inj hi)
        have hv := congrArg Units.val he
        simpa only [Units.val_mul, Units.val_mk0, mul_assoc] using hv
    | inr i =>
      have h (u v) : (x u).1 + (y v).1 = 0 ∧
          affineColour (e (x u).2) (e (y v).2) = i := by
        specialize hi u v
        unfold c at hi
        split at hi
        · exact ⟨by assumption, Sum.inr.inj hi⟩
        · contradiction
      let u₀ : Fin s := ⟨0, by omega⟩
      let u₁ : Fin s := ⟨1, by omega⟩
      let v₀ : Fin (d + 1) := 0
      let v₁ : Fin (d + 1) := ⟨1, by omega⟩
      have hₓ : e (x u₀).2 ≠ e (x u₁).2 := by
        intro he
        have he₁ : (x u₀).1 = (x u₁).1 := add_right_cancel ((h u₀ v₀).1.trans (h u₁ v₀).1.symm)
        exact (by decide : (0 : ℕ) ≠ 1)
          (congrArg Fin.val (x.injective (Prod.ext he₁ (e.injective he))))
      have hᵧ : e (y v₀).2 ≠ e (y v₁).2 := by
        intro he
        have he₁ : (y v₀).1 = (y v₁).1 := add_left_cancel ((h u₀ v₀).1.trans (h u₀ v₁).1.symm)
        exact (by decide : (0 : ℕ) ≠ 1)
          (congrArg Fin.val (y.injective (Prod.ext he₁ (e.injective he))))
      exact affineColour_no_rectangle hₓ hᵧ (h u₀ v₀).2 (h u₀ v₁).2 (h u₁ v₀).2 (h u₁ v₁).2

private lemma prime_interval_eventually {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ a * k < (p : ℝ) ∧ (p : ℝ) ≤ b * k := by
  let δ := (b - a) / a
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) ha
  obtain ⟨n₀, hn₀⟩ := prime_in_eventual_interval δ hδ
  have hka : Tendsto (fun k : ℕ => a * (k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [(tendsto_nat_floor_atTop.comp hka).eventually_ge_atTop n₀] with k hk
  obtain ⟨p, hp, hlt, hle⟩ := hn₀ _ hk
  have hfloor : (⌊a * (k : ℝ)⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hlt
  refine ⟨p, hp, (Nat.lt_floor_add_one _).trans_le hfloor, hle.trans ?_⟩
  calc
    _ ≤ (1 + δ) * (a * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by linarith)
    _ = b * k := by dsimp [δ]; field_simp; ring

private lemma prime_with_residual {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      a * k ≤ (p : ℝ) - 1 ∧ p - 1 ≤ r ^ 2 ∧ p - 1 + r ≤ k ∧ p ≤ k := by
  obtain ⟨b, hab, hb₁⟩ := exists_between hb
  obtain ⟨c, hbc, hc₁⟩ := exists_between hb₁
  have hba : 0 < b - a := sub_pos.mpr hab
  have hca : 0 < 1 - c := sub_pos.mpr hc₁
  have H := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [prime_interval_eventually (ha.trans hab) hbc,
    (H.const_mul_atTop hba).eventually_ge_atTop 1,
    H.eventually_ge_atTop ((2 / (1 - c)) ^ 2),
    eventually_ge_atTop (1 : ℕ)] with k hP hmargin hk hk₁
  obtain ⟨p, hp, hpl, hpu⟩ := hP
  have hp0 : 0 < p := hp.pos
  obtain ⟨r, hr, hrl, hru⟩ := Nat.bertrand p.sqrt (by
    exact Nat.ne_of_gt (Nat.le_sqrt.mpr (show 1 ^ 2 ≤ p from hp0)))
  have hrp : p ≤ r ^ 2 := (Nat.lt_succ_sqrt' p).le.trans
    (Nat.pow_le_pow_left (by omega) 2)
  have hpk : p ≤ k := by
    have h : c * (k : ℝ) ≤ (k : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁.le (Nat.cast_nonneg k)
    exact_mod_cast hpu.trans h
  have hrk : (r : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by
    have hh : r ^ 2 ≤ 4 * k := calc
      _ ≤ (2 * p.sqrt) ^ 2 := Nat.pow_le_pow_left hru 2
      _ = 4 * p.sqrt ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 ((Nat.sqrt_le' p).trans hpk)
    exact_mod_cast hh
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk₁
  have hrle : (r : ℝ) ≤ (1 - c) * k := by
    have hh := mul_le_mul_of_nonneg_left hk (sq_nonneg (1 - c))
    have he : (1 - c) ^ 2 * (2 / (1 - c)) ^ 2 = 4 := by field_simp; ring
    rw [he] at hh
    have hsq : (r : ℝ) ^ 2 ≤ ((1 - c) * (k : ℝ)) ^ 2 := by
      rw [mul_pow, pow_two (k : ℝ)]
      exact hrk.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hkpos.le)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq
  refine ⟨p, r, hp, hr, ?_, (Nat.sub_le _ _).trans hrp, ?_, hpk⟩
  · nlinarith
  · have hpr : (p : ℝ) + (r : ℝ) ≤ k := by nlinarith
    exact (Nat.add_le_add_right (Nat.sub_le p 1) _).trans (by exact_mod_cast hpr)

private lemma R_bigO (s t : ℕ) (ht : 0 < t) :
    (fun k : ℕ => (R k s t : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ t) := by
  apply IsBigO.of_bound ((s - 1 : ℕ) + (t : ℝ) ^ 2 + 1)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (k : ℝ) ≤ (k : ℝ) ^ t := by
    simpa using pow_le_pow_right₀ hk' (show 1 ≤ t from ht)
  have hkt₁ : (1 : ℝ) ≤ (k : ℝ) ^ t := hk'.trans hkt
  have H : (R k s t : ℝ) ≤ (s - 1 : ℕ) * (k : ℝ) ^ t +
      t * (1 + (k : ℝ) * (t - 1 : ℕ)) + 1 := by
    exact_mod_cast R_upper hk ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at H
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ t)]
  have J := mul_le_mul_of_nonneg_left hkt (show 0 ≤ (t : ℝ) ^ 2 by positivity)
  have J' := mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ (t : ℝ))
  nlinarith only [H, J, J', hkt₁]

private lemma R_equivalent_of_bounds {t : ℕ} (ht : 0 < t)
    (hUpper : ∀ k : ℕ, 0 < k → R k t t ≤ (k + 4) ^ t)
    (hLower : ∀ a : ℝ, 0 < a → a < 1 →
      ∀ᶠ k : ℕ in atTop, (a * (k : ℝ)) ^ t < (R k t t : ℝ)) :
    (fun k : ℕ => (R k t t : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ t) := by
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact (pow_pos (show (0 : ℝ) < k by exact_mod_cast hk) t).ne')]
  have upperLim : Tendsto (fun k : ℕ => (1 + 4 / (k : ℝ)) ^ t) atTop (nhds 1) := by
    have H := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, add_zero, one_pow] using
      ((H.const_mul 4).const_add 1).pow t
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨l', hll', hl'⟩ := exists_between (show max l 0 < 1 by simp [hl])
    have hl'₀ : 0 < l' := (le_max_right l 0).trans_lt hll'
    let b : ℝ := 1 - (1 - l') / (2 * t)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hδ : 0 < (1 - l') / (2 * t) := by positivity
    have hδ₁ : (1 - l') / (2 * t) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    have hb : 0 < b := sub_pos.mpr hδ₁
    have hb' : b < 1 := sub_lt_self _ hδ
    have hlb : l < b ^ t := by
      have H := bernoulli_sub t (by norm_num : (0 : ℝ) ≤ 1) hδ.le hδ₁.le
      change 1 ^ t - (t : ℝ) * ((1 - l') / (2 * t)) * 1 ^ (t - 1) ≤ b ^ t at H
      rw [one_pow, one_pow, mul_one] at H
      have he : (t : ℝ) * ((1 - l') / (2 * t)) = (1 - l') / 2 := by field_simp
      rw [he] at H
      linarith [show l < l' from (le_max_left l 0).trans_lt hll']
    filter_upwards [hLower b hb hb', eventually_ge_atTop (1 : ℕ)] with k hk hk'
    have hp : 0 < (k : ℝ) ^ t := pow_pos (by exact_mod_cast hk') _
    exact (lt_div_iff₀ hp).2
      ((mul_lt_mul_of_pos_right hlb hp).trans (by simpa only [mul_pow] using hk))
  · intro u hu
    filter_upwards [(tendsto_order.1 upperLim).2 u hu, eventually_ge_atTop (1 : ℕ)]
      with k hk hk'
    have hp : 0 < (k : ℝ) := by exact_mod_cast hk'
    have hle : (R k t t : ℝ) ≤ ((k : ℝ) + 4) ^ t := by exact_mod_cast hUpper k hk'
    refine (div_le_div_of_nonneg_right hle (pow_nonneg hp.le _)).trans_lt ?_
    rwa [← div_pow, add_div, div_self hp.ne']

private lemma R_two : (fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2) := by
  apply R_equivalent_of_bounds (by decide)
  · intro k hk
    have H := R_upper (s := 2) (t := 2) hk (by decide)
    norm_num at H
    exact H.trans (by nlinarith)
  · intro a ha ha'
    filter_upwards [prime_with_residual ha ha'] with k hk
    obtain ⟨p, r, hp, hr, hpa, hpr, hk, hpk⟩ := hk
    have h := affine_lower hp hpk (s := 2) (t := 2) (by decide) (by decide)
    have hh : (p : ℝ) ^ 2 < (R k 2 2 : ℝ) := by exact_mod_cast h
    exact (pow_le_pow_left₀ (by positivity) (by linarith : a * (k : ℝ) ≤ p) _).trans_lt hh

private lemma R_three : (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3) := by
  apply R_equivalent_of_bounds (by decide) (fun _ => R_upper_three)
  intro a ha ha'
  filter_upwards [prime_with_residual ha ha'] with k hk
  obtain ⟨p, r, hp, hr, hpa, hpr, hk, hpk⟩ := hk
  let : Fact p.Prime := ⟨hp⟩
  have h := norm_lower (d := 2) (s := 3) hr (by decide) (by decide) (by decide)
    (productFiberBound_two _) hpr hk
  have hh : (p : ℝ) ^ 2 * ((p : ℝ) - 1) < (R k 3 3 : ℝ) := by
    have H : ((p ^ 2 * (p - 1) : ℕ) : ℝ) < R k 3 3 := Nat.cast_lt.mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p from hp.pos), Nat.cast_one] using H
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  calc
    _ ≤ ((p : ℝ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hpa _
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
      rw [pow_succ]
      gcongr
      linarith
    _ < _ := hh

private lemma R_theta_of_productFiberBound
    (hbound : ∀ (K : Type) [Field K] (d : ℕ), ProductFiberBound K d)
    (s t : ℕ) (ht : 0 < t) (hs : (t - 1).factorial + 1 ≤ s) :
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t) := by
  refine ⟨R_bigO s t ht, ?_⟩
  apply IsBigO.of_bound ((2 : ℝ) ^ t)
  filter_upwards [prime_with_residual (by norm_num : 0 < (1 : ℝ) / 2) (by norm_num)] with k hk
  obtain ⟨p, r, hp, hr, hpa, hpr, hk, hpk⟩ := hk
  have hs₂ : 2 ≤ s := by have := Nat.factorial_pos (t - 1); omega
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have lower : (((1 : ℝ) / 2) * k) ^ t ≤ (R k s t : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    by_cases hd : d = 0
    · subst d
      have H : (p : ℝ) < R k s 1 := by exact_mod_cast star_lower hp hpk hs₂
      simpa using (show (1 : ℝ) / 2 * k ≤ p by linarith).trans H.le
    · let : Fact p.Prime := ⟨hp⟩
      have h := norm_lower (d := d) (s := s) hr hd (by simpa using hs) hs₂
        (hbound _ d) hpr hk
      have H : (p : ℝ) ^ d * ((p : ℝ) - 1) < R k s (d + 1) := by
        have H : ((p ^ d * (p - 1) : ℕ) : ℝ) < R k s (d + 1) := Nat.cast_lt.mpr h
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p from hp.pos), Nat.cast_one] using H
      calc
        _ ≤ ((p : ℝ) - 1) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hpa _
        _ ≤ (p : ℝ) ^ d * ((p : ℝ) - 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
        _ ≤ _ := H.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simpa only [mul_pow, ← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    using mul_le_mul_of_nonneg_left lower (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t)

end OMA.Erdos558

open OMA.Erdos558

theorem OMA.solution : type_of% @OMA.S_erdos_558.main := by
  refine ⟨fun _ _ _ hk _ _ => forces_R hk, R_two, R_three, R_theta_of_productFiberBound productFiberBound_all⟩
