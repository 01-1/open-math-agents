import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.LSeries.Deriv

/-!
Credit: @Krissy-H

Taylor expansion at 4 gives a sufficient criterion for entire continuation.
H1 is a coarse absolute-convergence bound, implied by the already merged
step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H1.
H2 is the remaining arithmetic
estimate on the even logarithmic moments. It is conjectural. Reflection across
the center recovers the left half-plane from the even part and the known
right half-plane.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

open scoped Topology NNReal ENNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → ∀ R : ℝ≥0,
    Summable fun m : ℕ ↦
      let b := (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] (fun n ↦ (E.LFunction n : ℂ))) 4
      ‖(b + (-1 : ℂ) ^ m * b) / (m.factorial : ℂ)‖ * (R : ℝ) ^ m

lemma convergence_of_known_step
    (h : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H1) : H1 := by
  intro K _ _ _ E _ _
  simpa using (h K E 3 (by norm_num)).abscissaOfAbsConv_le

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro hconv hmom K _ _ _ E _ hdegree
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let U : Set ℂ := {z | 3 < z.re}
  have hab : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal) := hconv K E hdegree
  have inside {z : ℂ} (hz : z ∈ U) : LSeries.abscissaOfAbsConv a < z.re :=
    lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (show (3 : ℝ) < z.re from hz))
  have hfour : (4 : ℂ) ∈ U := by change (3 : ℝ) < (4 : ℂ).re; norm_num
  have hF : AnalyticOnNhd ℂ (LSeries a) U :=
    fun z hz ↦ LSeries_analyticOnNhd a z (inside hz)
  let F := LSeries a
  let G : ℂ → ℂ := fun z ↦ F (8 - z)
  let V : Set ℂ := {z | z.re < 5}
  have hG : AnalyticOnNhd ℂ G V := by
    intro z hz
    have h : 8 - z ∈ U := by
      change 3 < ((8 : ℂ) - z).re
      change z.re < 5 at hz
      rw [Complex.sub_re]
      norm_num
      linarith
    exact (hF _ h).comp (analyticAt_const.fun_sub analyticAt_id)
  have h4V : (4 : ℂ) ∈ V := by change (4 : ℂ).re < 5; norm_num
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m (F + G) 4 / (m.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro R
    have hc (m : ℕ) : c m =
        (let b := (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] a) 4
         (b + (-1 : ℂ) ^ m * b) / (m.factorial : ℂ)) := by
      dsimp only [c]
      rw [iteratedDeriv_add (hF 4 hfour).contDiffAt (hG 4 h4V).contDiffAt]
      simp only [G, iteratedDeriv_comp_const_sub, show (8 : ℂ) - 4 = 4 by norm_num,
        smul_eq_mul, F, LSeries_iteratedDeriv _ (inside hfour)]
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, hc, a] using hmom K E hdegree R
  have hall := p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [hr])
  let S : ℂ → ℂ := fun z ↦ p.sum (z - 4)
  have hS (z : ℂ) : AnalyticAt ℂ S z :=
    (hall.analyticAt_of_mem (y := z - 4) (by simp [hr])).comp (f := fun w : ℂ ↦ w - 4)
      (analyticAt_id.fun_sub analyticAt_const)
  have hlocal : HasFPowerSeriesAt (F + G) p 4 :=
    ((hF _ hfour).add (hG _ h4V)).hasFPowerSeriesAt
  have hagree : F + G =ᶠ[𝓝 4] S :=
    hlocal.eventually_hasSum_sub.mono fun z hz ↦ hz.tsum_eq.symm
  have hsum : AnalyticOnNhd ℂ (F + G) (U ∩ V) :=
    fun z hz ↦ (hF z hz.1).add (hG z hz.2)
  have heq := hsum.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hS z)
    ((convex_halfSpace_re_gt 3).inter (convex_halfSpace_re_lt 5)).isPreconnected
    (show (4 : ℂ) ∈ U ∩ V from ⟨hfour, h4V⟩) hagree
  let L : ℂ → ℂ := fun z ↦ if 4 < z.re then F z else S z - G z
  have hL (z : ℂ) : AnalyticAt ℂ L z := by
    by_cases hz : 3 < z.re
    · apply (hF z hz).congr
      filter_upwards [(Complex.isOpen_re_gt 3).mem_nhds hz] with w hw
      by_cases h : 4 < w.re
      · change F w = if 4 < w.re then F w else S w - G w
        rw [if_pos h]
      · simp only [L, if_neg h]
        exact eq_sub_of_add_eq (heq (show w ∈ U ∩ V from ⟨hw, by
          change w.re < 5
          linarith⟩))
    · have h : z.re < 4 := by linarith
      apply ((hS z).sub (hG z (show z ∈ V by change z.re < 5; linarith))).congr
      filter_upwards [(Complex.isOpen_re_lt 4).mem_nhds h] with w hw
      simp [L, not_lt_of_ge (le_of_lt hw)]
  refine ⟨L, fun z ↦ (hL z).meromorphicAt, 4, ?_⟩
  intro x hx
  change (if 4 < (x : ℂ).re then F x else S x - G x) = WeierstrassCurve.LSeries E x
  rw [if_pos (show 4 < (x : ℂ).re from hx)]
  rfl

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1




