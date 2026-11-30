import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib

/-!
Credit: @Krissy-H

From the Dirichlet germ at 4, retain the even logarithmic moments and allow
an entire denominator normalized to 1 at 4. Bounds on its coefficients and
on their convolution with the even moments give entire denominator and
numerator functions. Reflection recovers a meromorphic continuation, including
across any denominator zeros on the overlap. The arithmetic bound remains open.
The coarse H1 bound follows from the merged number-field absolute-convergence
step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H1.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

open scoped Topology

theorem meromorphic_of_reflected_quotient (F A B : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z | 3 < z.re})
    (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z) (hb : B 4 ≠ 0)
    (hloc : A =ᶠ[𝓝 (4 : ℂ)] fun z ↦ B z * (F z + F (8 - z))) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = F z := by
  let U : Set ℂ := {z | 3 < z.re}
  let V : Set ℂ := {z | z.re < 5}
  let G : ℂ → ℂ := fun z ↦ F (8 - z)
  have hG : AnalyticOnNhd ℂ G V := by
    intro z hz
    have h : 8 - z ∈ U := by
      change 3 < ((8 : ℂ) - z).re
      change z.re < 5 at hz
      rw [Complex.sub_re]
      norm_num
      linarith
    exact (hF _ h).comp (analyticAt_const.fun_sub analyticAt_id)
  have hprod : AnalyticOnNhd ℂ (B * (F + G)) (U ∩ V) :=
    fun z hz ↦ (hB z).mul ((hF z hz.1).add (hG z hz.2))
  have h4 : (4 : ℂ) ∈ U ∩ V := by constructor <;> norm_num [U, V]
  have heq := (show AnalyticOnNhd ℂ A (U ∩ V) from fun z _ ↦ hA z)
    |>.eqOn_of_preconnected_of_eventuallyEq hprod
      ((convex_halfSpace_re_gt 3).inter (convex_halfSpace_re_lt 5)).isPreconnected h4 hloc
  have hnonzero (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 := by
    apply ((hB z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro h
    have all := (show AnalyticOnNhd ℂ B Set.univ from fun w _ ↦ hB w)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h
    exact hb (all (Set.mem_univ 4))
  let L : ℂ → ℂ := fun z ↦ if 3 < z.re then F z else A z / B z - G z
  refine ⟨L, ?_, fun z hz ↦ if_pos hz⟩
  intro z
  by_cases hz : 3 < z.re
  · apply (hF z hz).meromorphicAt.congr
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt 3).mem_nhds hz)] with w hw
    simp [L, hw]
  · have hv : z ∈ V := by change z.re < 5; linarith
    apply (((hA z).meromorphicAt.div (hB z).meromorphicAt).sub (hG z hv).meromorphicAt).congr
    filter_upwards [hnonzero z, nhdsWithin_le_nhds ((Complex.isOpen_re_lt 5).mem_nhds hv)] with w hn hw
    change A w / B w - G w = L w
    by_cases hu : 3 < w.re
    · rw [show L w = F w from if_pos hu, heq (show w ∈ U ∩ V from ⟨hu, hw⟩)]
      change B w * (F w + G w) / B w - G w = F w
      field_simp
      ring
    · exact (if_neg hu).symm

open scoped NNReal ENNReal

private theorem scalar_series_radius_top (b : ℕ → ℂ)
    (bound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) :
    (FormalMultilinearSeries.ofScalars ℂ b).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨C, hC⟩ := bound r
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  simpa only [FormalMultilinearSeries.ofScalars_norm] using hC

/-- A power series whose weighted coefficients are bounded at every radius is entire. -/
private theorem entire_scalar_series (b : ℕ → ℂ)
    (bound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) :
    ∀ z : ℂ, AnalyticAt ℂ (fun w ↦ FormalMultilinearSeries.ofScalarsSum b (w - 4)) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hr : p.radius = ⊤ := scalar_series_radius_top b bound
  intro z
  have hp := p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [hr])
  exact (hp.analyticAt_of_mem (y := z - 4) (by simp [hr])).comp
    (f := fun w : ℂ ↦ w - 4) (analyticAt_id.fun_sub analyticAt_const)

/-- Cauchy products use the coefficient antidiagonal. The coefficient bounds
apply to the denominator and the regularized numerator independently. -/
theorem meromorphic_of_reflected_coefficients (F : ℂ → ℂ) (b c d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z | 3 < z.re})
    (hc : HasFPowerSeriesAt (fun z ↦ F z + F (8-z)) (FormalMultilinearSeries.ofScalars ℂ c) 4)
    (hb0 : b 0 = 1)
    (hd : ∀ n, d n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2)
    (hb : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C)
    (hdBound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖d n‖ * (r : ℝ)^n ≤ C) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = F z := by
  let A : ℂ → ℂ := fun z ↦ FormalMultilinearSeries.ofScalarsSum d (z - 4)
  let B : ℂ → ℂ := fun z ↦ FormalMultilinearSeries.ofScalarsSum b (z - 4)
  have hB4 : B 4 ≠ 0 := by simp [B, hb0]
  apply meromorphic_of_reflected_quotient F A B hF (entire_scalar_series d hdBound)
    (entire_scalar_series b hb) hB4
  filter_upwards [hc.eventually_hasSum_sub] with z hz
  let w := z - 4
  have hs : HasSum (fun n ↦ c n * w^n) (F z + F (8-z)) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, w] using hz
  have hbn : Summable fun n ↦ ‖b n * w^n‖ := by
    let p := FormalMultilinearSeries.ofScalars ℂ b
    have rad : p.radius = ⊤ := scalar_series_radius_top b hb
    have h := p.summable_norm_apply (x := w) (by simp [rad])
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
  change FormalMultilinearSeries.ofScalarsSum d w =
    FormalMultilinearSeries.ofScalarsSum b w * (F z + F (8-z))
  rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]
  rw [← hs.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hbn hs.summable.norm]
  apply tsum_congr
  intro n
  rw [hd, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have h : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← h, pow_add]
  ring


/-- Sufficient arithmetic criterion for meromorphic continuation. The input c
is the normalized Taylor coefficient of the reflected sum; all odd c vanish. -/
theorem lseries_meromorphic_of_even_convolution (a b c d : ℕ → ℂ)
    (hab : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal))
    (hc : ∀ m, c m =
      (let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
       (v + (-1 : ℂ)^m * v) / m.factorial))
    (hb0 : b 0 = 1)
    (hd : ∀ m, d m = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, b ij.1 * c ij.2)
    (hb : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C)
    (hdBound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖d n‖ * (r : ℝ)^n ≤ C) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = LSeries a z := by
  let F := LSeries a
  let G : ℂ → ℂ := fun z ↦ F (8-z)
  have inside {z : ℂ} (hz : 3 < z.re) : LSeries.abscissaOfAbsConv a < z.re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  have h4 : (3 : ℝ) < (4 : ℂ).re := by norm_num
  have hf : AnalyticOnNhd ℂ F {z | 3 < z.re} := fun z hz ↦ LSeries_analyticOnNhd a z (inside hz)
  have hg : AnalyticAt ℂ G 4 := by
    apply (hf _ (show 3 < ((8 : ℂ) - 4).re by norm_num)).comp
      (f := fun z : ℂ ↦ 8-z) (analyticAt_const.fun_sub analyticAt_id)
  apply meromorphic_of_reflected_coefficients F b c d hf _ hb0 hd hb hdBound
  have heq : (fun m ↦ iteratedDeriv m (F + G) 4 / (m.factorial : ℂ)) = c := by
    funext m
    rw [hc, iteratedDeriv_add (hf 4 h4).contDiffAt hg.contDiffAt]
    simp only [G, iteratedDeriv_comp_const_sub, show (8 : ℂ) - 4 = 4 by norm_num,
      smul_eq_mul, F, LSeries_iteratedDeriv _ (inside h4)]
  exact heq ▸ ((hf 4 h4).add hg).hasFPowerSeriesAt

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal)

/-- A normalizing denominator and its product with the reflected Taylor series
have coefficients bounded at every radius. Taking the denominator constant
recovers the sufficient entire-continuation criterion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

lemma convergence_of_known_step
    (h : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H1) : H1 := by
  intro K _ _ _ E _ _
  simpa using (h K E 3 (by norm_num)).abscissaOfAbsConv_le

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro hconv hcoeff K _ _ _ E _ hdegree
  obtain ⟨b, hb0, hb, hd⟩ := hcoeff K E hdegree
  obtain ⟨L, hL, hagree⟩ :=
    lseries_meromorphic_of_even_convolution (fun n ↦ (E.LFunction n : ℂ)) b _ _
      (hconv K E hdegree) (fun _ ↦ rfl) hb0 (fun _ ↦ rfl) hb hd
  exact ⟨L, hL, 3, fun x hx ↦ hagree x hx⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

