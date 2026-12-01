import OMAStatements.S_mo_173099
import Mathlib
open OMA.S_mo_173099
private theorem cdf (k m : ℝ) : ∃ F : ℝ ≃o ℝ, (∀ x, HasDerivAt F (w k m x / Z k m) x) ∧ (∀ x, F (x+2*Real.pi) = F x + 1) ∧ 0 < Z k m := by
  have hc : Continuous (w k m) := by unfold w; fun_prop
  have hp (x : ℝ) : 0 < w k m x := Real.exp_pos _
  have hz : 0 < Z k m := by
    unfold Z
    apply intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable 0 (2*Real.pi)) hp
    positivity
  let F := fun t : ℝ => (∫ x in 0..t, w k m x) / Z k m
  have hd (x) : HasDerivAt F (w k m x / Z k m) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.div_const _
  have hm : StrictMono F := strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact div_pos (hp x) hz
  have per : Function.Periodic (w k m) (2*Real.pi) := by intro x; unfold w; rw [show x+2*Real.pi-m = (x-m)+2*Real.pi by ring, Real.cos_add_two_pi]
  have shift (x : ℝ) : F (x+2*Real.pi) = F x + 1 := by
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+2*Real.pi)), per.intervalIntegral_add_eq x 0, zero_add, add_div]
    rw [show (∫ (x : ℝ) in 0..2*Real.pi, w k m x) = Z k m by rfl, div_self hz.ne']
  have alln (n : ℕ) (x : ℝ) : F (x + n*(2*Real.pi)) = F x + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show x+((n:ℝ)+1)*(2*Real.pi) = (x+n*(2*Real.pi))+2*Real.pi by ring, shift, ih]
      ring
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| + |F 0|)
    have hupper : F ((n:ℝ)*(2*Real.pi)) = F 0 + n := by
      simpa using alln n 0
    have hlower : F (-((n:ℝ)*(2*Real.pi))) = F 0 - n := by
      have h := alln n (-((n:ℝ)*(2*Real.pi)))
      have he : -((n:ℝ)*(2*Real.pi)) + (n:ℝ)*(2*Real.pi) = 0 := by ring
      rw [he] at h
      linarith
    have hy : y ∈ Set.Icc (F (-((n:ℝ)*(2*Real.pi)))) (F ((n:ℝ)*(2*Real.pi))) := by
      constructor <;> linarith [le_abs_self y, neg_abs_le y, le_abs_self (F 0), neg_abs_le (F 0)]
    exact intermediate_value_univ _ _ hcont hy
  exact ⟨hm.orderIsoOfSurjective F hsur, hd, shift, hz⟩
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro a b u v ha hb
  obtain ⟨A,hA,sA,zA⟩ := cdf a u
  obtain ⟨B,hB,sB,zB⟩ := cdf b v
  let T := fun x => B.symm (A x)
  refine ⟨T, B.symm.bijective.comp A.bijective, ?_, ?_⟩
  · intro x; apply B.injective; simp [T, sA, sB]
  · intro x
    have pos : 0 < w b v (T x) / Z b v := div_pos (Real.exp_pos _) zB
    have hi := (hB (T x)).of_local_left_inverse (g := B.symm) (a := A x) B.symm.continuous.continuousAt pos.ne' (Filter.Eventually.of_forall B.apply_symm_apply)
    have h := hi.comp x (hA x)
    refine ⟨h.differentiableAt, ?_⟩
    change |deriv (B.symm ∘ A) x| * _ = _
    rw [h.deriv]
    have hp : 0 < (w b v (T x) / Z b v)⁻¹ * (w a u x / Z a u) := mul_pos (inv_pos.mpr pos) (div_pos (Real.exp_pos _) zA)
    rw [abs_of_pos hp]
    calc
      (w b v (T x) / Z b v)⁻¹ * (w a u x / Z a u) * (w b v (T x) / Z b v) = (w a u x / Z a u) * ((w b v (T x) / Z b v)⁻¹ * (w b v (T x) / Z b v)) := by ring
      _ = w a u x / Z a u := by rw [inv_mul_cancel₀ pos.ne', mul_one]
