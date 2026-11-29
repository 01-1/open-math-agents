import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48
import Mathlib

/-!
# N / (log N)^(1+ε) is o(N / log N)

Step H2 of reduction R48 of Erdős 142, lower-bound variant (reduction by @zangetsu787).

Proof. For large N the quotient of the two functions is (log N)^(-ε), which tends to 0 because
log N tends to infinity and ε > 0.
-/

namespace OMALittleO2

open Filter Asymptotics

/-- N / (log N)^(1+ε) is o(N / log N): the quotient is (log N)^(-ε), which tends to 0. -/
theorem lo (ε : ℝ) (hε : 0 < ε) :
    (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + ε)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-ε)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hε).comp hlog
  have heq : (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + ε)) =ᶠ[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ (-ε) * ((N : ℝ) / Real.log (N : ℝ))) := by
    filter_upwards [hlog.eventually_gt_atTop 0] with N hN
    rw [Real.rpow_add hN, Real.rpow_one, Real.rpow_neg hN.le]
    have h1 : (Real.log (N : ℝ)) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hN ε).ne'
    field_simp
  refine IsLittleO.congr' ?_ heq.symm (EventuallyEq.refl _ _)
  have h1 : (fun N : ℕ => (Real.log (N : ℝ)) ^ (-ε)) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr hh
  simpa using h1.mul_isBigO (isBigO_refl (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) atTop)

end OMALittleO2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48.H2 :=
  fun ε hε => OMALittleO2.lo ε hε
