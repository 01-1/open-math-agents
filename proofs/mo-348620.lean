import OMAStatements.S_mo_348620
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homotopy.Lifting

open Set Filter MeasureTheory Topology

namespace OMA.S_mo_348620

private lemma germ_Icc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝[Ioi t] t, s ∈ Icc (0 : ℝ) 1 :=
  nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)

private lemma tangent {a : ℂ} {x y : ℝ → ℂ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : DifferentiableWithinAt ℝ x (Ioi t) t)
    (hy : DifferentiableWithinAt ℝ y (Ioi t) t)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, cubic a (x s) (y s) = 0) :
    yNumer a (x t) (y t) * speed x t = xDenom a (x t) (y t) * speed y t := by
  have hd : HasDerivWithinAt (fun s => cubic a (x s) (y s))
      (3 * x t ^ 2 * speed x t + 3 * y t ^ 2 * speed y t -
        3 * a * (speed x t * y t + x t * speed y t)) (Ioi t) t := by
    simpa only [cubic, speed, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Nat.reduceSub, Nat.cast_ofNat, mul_assoc] using
      (((hx.hasDerivWithinAt.pow 3).add (hy.hasDerivWithinAt.pow 3)).sub
        ((hx.hasDerivWithinAt.mul hy.hasDerivWithinAt).const_mul (3 * a))).sub_const (1 : ℂ)
  have hzero : HasDerivWithinAt (fun s => cubic a (x s) (y s)) 0 (Ioi t) t := by
    refine (hasDerivWithinAt_const t (Ioi t) (0 : ℂ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [germ_Icc ht] with s hs using hc s hs
    · exact hc t (Ioo_subset_Icc_self ht)
  have hv := (hd.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
    (hzero.derivWithin (uniqueDiffWithinAt_Ioi t))
  unfold yNumer xDenom
  linear_combination -hv / 3

private lemma velocity {a : ℂ} {x y : ℝ → ℂ} {t : ℝ}
    (hr : xDenom a (x t) (y t) ≠ 0 ∨ yNumer a (x t) (y t) ≠ 0)
    (htan : yNumer a (x t) (y t) * speed x t = xDenom a (x t) (y t) * speed y t) :
    speed x t = xDenom a (x t) (y t) * dixonIntegrand a x y t ∧
      speed y t = yNumer a (x t) (y t) * dixonIntegrand a x y t := by
  by_cases hd : xDenom a (x t) (y t) = 0
  · have he := hr.resolve_left (not_ne_iff.mpr hd)
    simp only [hd, zero_mul] at htan
    rw [dixonIntegrand, if_neg (not_ne_iff.mpr hd), hd, zero_mul]
    exact ⟨(mul_eq_zero.mp htan).resolve_left he, by field_simp⟩
  · rw [dixonIntegrand, if_pos hd]
    constructor
    · field_simp
    · rw [← mul_div_assoc]
      apply (eq_div_iff hd).2
      linear_combination -htan

private lemma chart_ne_zero {a x y : ℂ} (ha : a ^ 3 + 1 ≠ 0)
    (hc : cubic a x y = 0) : x + y + a ≠ 0 := by
  intro h
  apply ha
  unfold cubic at hc
  linear_combination -hc + (x ^ 2 - x * y + y ^ 2 - a * (x + y) + a ^ 2) * h

private lemma discriminant (a : ℂ) :
    g₂ a ^ 3 - 27 * g₃ a ^ 2 = -(a ^ 3 + 1) ^ 3 / 27 := by
  unfold g₂ g₃
  ring

private lemma curve_image {a x y : ℂ} (hs : x + y + a ≠ 0) (hc : cubic a x y = 0) :
    weierstrassY a x y ^ 2 = 4 * weierstrassX a x y ^ 3 -
      g₂ a * weierstrassX a x y - g₃ a := by
  unfold weierstrassX weierstrassY g₂ g₃ cubic at *
  linear_combination (norm := skip) (4 * (1 + a ^ 3) ^ 2 / (27 * (x + y + a) ^ 3)) * hc
  field_simp
  ring

private lemma weierstrass_chart_ne_zero {G₂ G₃ u v : ℂ}
    (hdisc : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) (hc : v ^ 2 = 4 * u ^ 3 - G₂ * u - G₃)
    (hv : v = 0) : 12 * u ^ 2 - G₂ ≠ 0 := by
  intro h
  have h₂ : G₂ = 12 * u ^ 2 := (sub_eq_zero.mp h).symm
  rw [hv, h₂] at hc
  have h₃ : G₃ = -8 * u ^ 3 := by linear_combination hc
  apply hdisc
  rw [h₂, h₃]
  ring

private lemma chart_velocities {a : ℂ} {x y : ℝ → ℂ} {t : ℝ}
    (hx : DifferentiableWithinAt ℝ x (Ioi t) t)
    (hy : DifferentiableWithinAt ℝ y (Ioi t) t)
    (hs : x t + y t + a ≠ 0) (hc : cubic a (x t) (y t) = 0)
    {k : ℂ} (hdx : speed x t = xDenom a (x t) (y t) * k)
    (hdy : speed y t = yNumer a (x t) (y t) * k) :
    speed (fun s => weierstrassX a (x s) (y s)) t = weierstrassY a (x t) (y t) * k ∧
    2 * speed (fun s => weierstrassY a (x s) (y s)) t =
      (12 * weierstrassX a (x t) (y t) ^ 2 - g₂ a) * k := by
  have hden := ((hx.hasDerivWithinAt.add hy.hasDerivWithinAt).add_const a).const_mul (3 : ℂ)
  have hden₀ : 3 * (x t + y t + a) ≠ 0 := mul_ne_zero (by norm_num) hs
  have hu := (((hasDerivWithinAt_const t (Ioi t) (1 + a ^ 3)).div hden hden₀).sub_const
    (a ^ 2 / 4)).derivWithin (uniqueDiffWithinAt_Ioi t)
  have hv := (((hx.hasDerivWithinAt.sub hy.hasDerivWithinAt).const_mul (1 + a ^ 3)).div
    hden hden₀).derivWithin (uniqueDiffWithinAt_Ioi t)
  change speed (fun s => weierstrassX a (x s) (y s)) t = _ at hu
  change speed (fun s => weierstrassY a (x s) (y s)) t = _ at hv
  rw [hu, hv]
  change derivWithin x (Ioi t) t = _ at hdx
  change derivWithin y (Ioi t) t = _ at hdy
  rw [hdx, hdy]
  simp only [Pi.add_apply, Pi.sub_apply, zero_mul, zero_sub]
  unfold weierstrassX weierstrassY xDenom yNumer g₂ cubic at *
  constructor
  · field_simp
    ring
  · linear_combination (norm := skip) (4 * (1 + a ^ 3) * k / (3 * (x t + y t + a) ^ 2)) * hc
    field_simp
    ring

private lemma elliptic_formula {a : ℂ} {x y : ℝ → ℂ}
    (ha : a ^ 3 + 1 ≠ 0)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, cubic a (x t) (y t) = 0 ∧
      (xDenom a (x t) (y t) ≠ 0 ∨ yNumer a (x t) (y t) ≠ 0))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ x (Ioi t) t ∧
      DifferentiableWithinAt ℝ y (Ioi t) t) :
    let u := fun t => weierstrassX a (x t) (y t)
    let v := fun t => weierstrassY a (x t) (y t)
    g₂ a ^ 3 - 27 * g₃ a ^ 2 ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, v t ^ 2 = 4 * u t ^ 3 - g₂ a * u t - g₃ a) ∧
      (∫ t in (0 : ℝ)..1, dixonIntegrand a x y t) = weierstrassIntegral (g₂ a) u v := by
  have hdisc : g₂ a ^ 3 - 27 * g₃ a ^ 2 ≠ 0 := by
    rw [discriminant]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) (by norm_num)
  have hchart t ht := chart_ne_zero ha (hc t ht).1
  have himage t ht := curve_image (hchart t ht) (hc t ht).1
  refine ⟨hdisc, himage, ?_⟩
  unfold weierstrassIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (zero_le_one' ℝ), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht
  have htc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hxy := velocity (hc t htc).2 (tangent ht (hd t ht).1 (hd t ht).2 fun s hs => (hc s hs).1)
  have huv := chart_velocities (hd t ht).1 (hd t ht).2 (hchart t htc) (hc t htc).1 hxy.1 hxy.2
  dsimp
  by_cases hv : weierstrassY a (x t) (y t) = 0
  · rw [if_neg (not_ne_iff.mpr hv), huv.2]
    exact (mul_div_cancel_left₀ _ (weierstrass_chart_ne_zero hdisc (himage t htc) hv)).symm
  · rw [if_pos hv, huv.1]
    exact (mul_div_cancel_left₀ _ hv).symm

private def otherFactor (a x y : ℂ) : ℂ :=
  y ^ 2 + y * (1 + a * x) + (1 + a * x) ^ 2 - 3 * a * x

private lemma factorization {a x y : ℂ} (ha : a ^ 3 + 1 = 0) :
    cubic a x y = (y - (1 + a * x)) * otherFactor a x y := by
  unfold cubic otherFactor
  linear_combination x ^ 3 * ha

private lemma line_denoms {a x : ℂ} (ha : a ^ 3 + 1 = 0) :
    xDenom a x (1 + a * x) = 1 + a * x + (a * x) ^ 2 ∧
    yNumer a x (1 + a * x) = a * xDenom a x (1 + a * x) := by
  unfold xDenom yNumer
  constructor
  · ring
  · linear_combination -x ^ 2 * ha

private lemma stays_on_line {a : ℂ} {x y : ℝ → ℂ} (ha : a ^ 3 + 1 = 0)
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 1)
    (hx : ContinuousOn x (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, cubic a (x t) (y t) = 0 ∧
      (xDenom a (x t) (y t) ≠ 0 ∨ yNumer a (x t) (y t) ≠ 0)) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t = 1 + a * x t := by
  let F (t : unitInterval) := y t - (1 + a * x t)
  let Q (t : unitInterval) := otherFactor a (x t) (y t)
  have hF : Continuous F := by
    dsimp only [F]
    exact hy.domRestrict.sub (continuous_const.add (hx.domRestrict.const_mul a))
  have hQ : Continuous Q := by
    have hcx : Continuous (fun t : unitInterval => x t) := hx.domRestrict
    have hcy : Continuous (fun t : unitInterval => y t) := hy.domRestrict
    have hlin : Continuous (fun t : unitInterval => 1 + a * x t) :=
      continuous_const.add (hcx.const_mul a)
    exact (((hcy.pow 2).add (hcy.mul hlin)).add (hlin.pow 2)).sub (hcx.const_mul (3 * a))
  let U := {t | Q t ≠ 0}
  let V := {t | F t ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hQ continuous_const
  have hV : IsOpen V := isOpen_ne_fun hF continuous_const
  have hprod (t : unitInterval) : F t * Q t = 0 := by
    change (y t - (1 + a * x t)) * otherFactor a (x t) (y t) = 0
    rw [← factorization ha]
    exact (hc _ t.2).1
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    exact fun t hqt hft => (mul_ne_zero hft hqt) (hprod t)
  have hcover : (univ : Set unitInterval) ⊆ U ∪ V := by
    intro t _
    by_cases hft : F t = 0
    · left
      have hline : y t = 1 + a * x t := sub_eq_zero.mp hft
      have hgood : xDenom a (x t) (1 + a * x t) ≠ 0 := by
        have hr := (hc _ t.2).2
        rw [hline, (line_denoms ha).2] at hr
        intro hbad
        simp [hbad] at hr
      change otherFactor a (x t) (y t) ≠ 0
      rw [hline, show otherFactor a (x t) (1 + a * x t) =
        3 * xDenom a (x t) (1 + a * x t) by unfold otherFactor xDenom; ring]
      exact mul_ne_zero (by norm_num) hgood
    · exact Or.inr hft
  have hstart : (univ ∩ U).Nonempty := by
    refine ⟨0, mem_univ _, ?_⟩
    change otherFactor a (x 0) (y 0) ≠ 0
    norm_num [hx₀, hy₀, otherFactor]
  have hsub := IsPreconnected.subset_left_of_subset_union hU hV hdisj hcover hstart
    isPreconnected_univ
  intro t ht
  let ti : unitInterval := ⟨t, ht⟩
  have hmem : ti ∈ U := hsub (mem_univ ti)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod ti)).resolve_right hmem)

private lemma roots :
    rootPlus + rootMinus = -1 ∧ rootPlus * rootMinus = 1 ∧ rootPlus ≠ rootMinus := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hb : (((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 2 = -3 := by
    rw [mul_pow, hs, Complex.I_sq]
    ring
  unfold rootPlus rootMinus
  constructor
  · ring
  constructor
  · linear_combination -hb / 4
  · intro he
    have hz : ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I = 0 := by linear_combination he
    rw [hz] at hb
    norm_num at hb

private lemma root_factor (w : ℂ) :
    (w - rootPlus) * (w - rootMinus) = 1 + w + w ^ 2 := by
  linear_combination roots.2.1 - w * roots.1

private lemma normalized_log_exists {R : ℝ → ℂ} (hR : ContinuousOn R (Icc 0 1))
    (hR₀ : R 0 = 1) (hn : ∀ t ∈ Icc (0 : ℝ) 1, R t ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = R t := by
  let path : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨R t, hn _ t.2⟩, hR.domRestrict.subtype_mk _⟩
  have h₀ : path 0 = ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ := by
    apply Subtype.ext
    change R 0 = Complex.exp 0
    simpa using hR₀
  let lift := Complex.isCoveringMap_exp.liftPath path 0 h₀
  have hlift := Complex.isCoveringMap_exp.liftPath_lifts path 0 h₀
  have hzero : lift 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero path 0 h₀
  let L (t : ℝ) := lift (projIcc 0 1 zero_le_one t)
  refine ⟨L, (lift.continuous.comp continuous_projIcc).continuousOn, ?_, ?_⟩
  · simpa [L, projIcc_left] using hzero
  · intro t ht
    have he := congrArg Subtype.val (congr_fun hlift (⟨t, ht⟩ : unitInterval))
    have hproj : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ :=
      projIcc_of_mem _ ht
    change Complex.exp (lift (⟨t, ht⟩ : unitInterval)) = R t at he
    change Complex.exp (lift (projIcc 0 1 zero_le_one t)) = R t
    rwa [hproj]

private lemma log_derivative {R L : ℝ → ℂ} {R' : ℂ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hL : ContinuousOn L (Icc 0 1))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (L s) = R s)
    (hR : HasDerivWithinAt R R' (Ioi t) t) :
    HasDerivWithinAt L (R' / R t) (Ioi t) t := by
  have het := he t (Ioo_subset_Icc_self ht)
  have hRt : R t ≠ 0 := het ▸ Complex.exp_ne_zero _
  have hnorm : HasDerivWithinAt (fun s => R s / R t) (R' / R t) (Ioi t) t :=
    hR.div_const (R t)
  have h₁ : R t / R t = 1 := div_self hRt
  have hg := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hlog := (hg.scomp_hasDerivWithinAt_of_eq t hnorm h₁.symm).const_add (L t)
  have hd : HasDerivWithinAt (fun s => L t + Complex.log (R s / R t))
      (R' / R t) (Ioi t) t := by
    simpa [Function.comp_def] using hlog
  apply hd.congr_of_eventuallyEq
  · have hcont : ContinuousAt (fun s => (L s - L t).im) t :=
      Complex.continuous_im.continuousAt.comp
        ((hL.continuousAt (Icc_mem_nhds ht.1 ht.2)).sub continuousAt_const)
    have hopen : ∀ᶠ s in 𝓝[Ioi t] t, (L s - L t).im ∈ Ioo (-Real.pi) Real.pi := by
      apply nhdsWithin_le_nhds
      exact hcont (Ioo_mem_nhds (by simpa using neg_lt_zero.mpr Real.pi_pos)
        (by simpa using Real.pi_pos))
    filter_upwards [germ_Icc ht, hopen] with s hs hstrip
    have hex : Complex.exp (L s - L t) = R s / R t := by
      rw [Complex.exp_sub, he s hs, het]
    rw [← hex, Complex.log_exp hstrip.1 hstrip.2.le]
    ring
  · simp [h₁]

private lemma cross_ratio_derivative {a : ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hx : DifferentiableWithinAt ℝ x (Ioi t) t)
    (hp : a * x t - rootPlus ≠ 0) (hm : a * x t - rootMinus ≠ 0) :
    HasDerivWithinAt (fun s => crossRatio a (x s))
      (crossRatio a (x t) *
        ((a * (rootPlus - rootMinus)) * (speed x t / (1 + a * x t + (a * x t) ^ 2))))
      (Ioi t) t := by
  have hp' := (hx.hasDerivWithinAt.const_mul a).sub_const rootPlus
  have hm' := (hx.hasDerivWithinAt.const_mul a).sub_const rootMinus
  have hd := (hp'.div hm' hm).mul_const (rootMinus / rootPlus)
  have hh : HasDerivWithinAt (fun s => crossRatio a (x s)) _ (Ioi t) t := hd
  convert hh using 1
  rw [← root_factor]
  unfold crossRatio speed
  field_simp
  ring

private lemma elementary_formula {a : ℂ} {x y : ℝ → ℂ} (ha : a ^ 3 + 1 = 0)
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 1)
    (hx : ContinuousOn x (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, cubic a (x t) (y t) = 0 ∧
      (xDenom a (x t) (y t) ≠ 0 ∨ yNumer a (x t) (y t) ≠ 0))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ x (Ioi t) t ∧
      DifferentiableWithinAt ℝ y (Ioi t) t)
    (hint : IntervalIntegrable (dixonIntegrand a x y) volume 0 1) :
    (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = crossRatio a (x t)) ∧
    ∀ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) → L 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = crossRatio a (x t)) →
      (∫ t in (0 : ℝ)..1, dixonIntegrand a x y t) =
        L 1 / (a * (rootPlus - rootMinus)) := by
  have hline := stays_on_line ha hx₀ hy₀ hx hy hc
  have hden (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : xDenom a (x t) (y t) ≠ 0 := by
    intro hbad
    have hr := (hc t ht).2
    rw [hline t ht, (line_denoms ha).2] at hr
    rw [hline t ht] at hbad
    simp [hbad] at hr
  have hprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (a * x t - rootPlus) * (a * x t - rootMinus) ≠ 0 := by
    rw [root_factor, ← (line_denoms ha).1, ← hline t ht]
    exact hden t ht
  have hp t ht := left_ne_zero_of_mul (hprod t ht)
  have hm t ht := right_ne_zero_of_mul (hprod t ht)
  have hrp : rootPlus ≠ 0 := left_ne_zero_of_mul (by rw [roots.2.1]; exact one_ne_zero)
  have hrm : rootMinus ≠ 0 := right_ne_zero_of_mul (by rw [roots.2.1]; exact one_ne_zero)
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : crossRatio a (x t) ≠ 0 :=
    mul_ne_zero (div_ne_zero (hp t ht) (hm t ht)) (div_ne_zero hrm hrp)
  have hR : ContinuousOn (fun t => crossRatio a (x t)) (Icc 0 1) :=
    (((hx.const_mul a).sub continuousOn_const).div ((hx.const_mul a).sub continuousOn_const)
      hm).mul continuousOn_const
  have hR₀ : crossRatio a (x 0) = 1 := by
    rw [hx₀]
    simp only [crossRatio, mul_zero, zero_sub, neg_div_neg_eq]
    field_simp
  refine ⟨normalized_log_exists hR hR₀ hn, ?_⟩
  intro L hL hL₀ he
  let c := a * (rootPlus - rootMinus)
  have hc₀ : c ≠ 0 := by
    apply mul_ne_zero _ (sub_ne_zero.mpr roots.2.2)
    intro hzero
    simp [hzero] at ha
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt L (c * dixonIntegrand a x y t) (Ioi t) t := by
    have htc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hD :
        dixonIntegrand a x y t = speed x t / (1 + a * x t + (a * x t) ^ 2) := by
      rw [dixonIntegrand, if_pos (hden t htc), hline t htc, (line_denoms ha).1]
    have hh := log_derivative ht hL he (cross_ratio_derivative (hd t ht).1 (hp t htc) (hm t htc))
    rw [← hD, mul_div_cancel_left₀ _ (hn t htc)] at hh
    exact hh
  have hfund := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    zero_le_one hL hder (hint.const_mul c)
  rw [intervalIntegral.integral_const_mul, hL₀, sub_zero] at hfund
  exact (eq_div_iff hc₀).2 (by simpa [mul_comm] using hfund)

end OMA.S_mo_348620

open OMA.S_mo_348620 in
theorem OMA.solution : type_of% @OMA.S_mo_348620.main := by
  intro a x y hx₀ hy₀ hx hy hc hd hint
  exact ⟨fun ha => elliptic_formula ha hc hd,
    fun ha => elementary_formula ha hx₀ hy₀ hx hy hc hd hint⟩
