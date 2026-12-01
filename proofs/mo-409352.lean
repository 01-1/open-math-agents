import OMAStatements.S_mo_409352

/-!
Proof of MathOverflow 409352 (`OMA.S_mo_409352.main`).

Take `n = 2` and `M = B(0, 1) \ {0} ⊂ ℝ²`, the punctured open unit disk. `M` is nonempty, bounded,
connected, and open in `ℝ²` (hence a 2-dimensional smooth submanifold of `ℝ²`). For any `r > 0`:
* If `r < 1`, then every point `z` of the closed ball `D_r(0)` either lies directly in `M`
  (when `z ≠ 0`) or lies within distance `r/2 ≤ r` of `(r/2, 0) ∈ M` (when `z = 0`). Thus
  `D_r(0) ⊆ inflate r M`, so `0 ∈ erode r (inflate r M)`, contradicting `0 ∉ M`.
* If `1 ≤ r`, then no closed ball `D_r(x)` can fit inside `B(0, 1)` (since `x ± r e₀ ∈ D_r(x)`
  have distance `2r ≥ 2`, while any two points of `B(0, 1)` have distance `< 2`). Hence
  `erode r M = ∅` and `inflate r (erode r M) = ∅ ≠ M`.
-/

namespace OMA.P_mo_409352

open OMA.S_mo_409352

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def M : Set Plane := Metric.ball (0 : Plane) 1 \ {(0 : Plane)}

noncomputable def e0 : Plane := EuclideanSpace.single 0 (1 : ℝ)

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

lemma M_isOpen : IsOpen M :=
  Metric.isOpen_ball.sdiff isClosed_singleton

lemma half_e0_mem_M : ((1 / 2 : ℝ) • e0) ∈ M := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_e0]
    norm_num
  · intro h
    have hn := congrArg norm h
    rw [norm_smul, norm_e0, norm_zero] at hn
    norm_num at hn

end OMA.P_mo_409352

open OMA.P_mo_409352 OMA.S_mo_409352 in
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨2, M, M_isOpen, ?_⟩
  rintro ⟨r, hr, h1, h2⟩
  by_cases hr1 : r < 1
  · have hzero : (0 : Plane) ∈ erode r (inflate r M) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [inflate, Set.mem_iUnion₂]
      by_cases hzn : z = 0
      · refine ⟨(r / 2 : ℝ) • e0, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_e0,
              Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith
          · intro h
            have hn := congrArg norm h
            rw [norm_smul, norm_e0, norm_zero, Real.norm_eq_abs,
              abs_of_pos (by linarith)] at hn
            linarith
        · rw [hzn, Metric.mem_closedBall, dist_zero_left, norm_smul, norm_e0,
            Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith
      · refine ⟨z, ⟨?_, hzn⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          linarith
        · rw [Metric.mem_closedBall, dist_self]
          exact le_of_lt hr
    rw [h1] at hzero
    exact hzero.2 rfl
  · have herode : erode r M = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hp : x + r • e0 ∈ M := by
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0,
          Real.norm_eq_abs, abs_of_pos hr]
        linarith
      have hm : x - r • e0 ∈ M := by
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_e0,
          Real.norm_eq_abs, abs_of_pos hr]
        linarith
      have hp1 : ‖x + r • e0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      have hm1 : ‖x - r • e0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hm.1
      have hdiff : (x + r • e0) - (x - r • e0) = (2 * r) • e0 := by
        rw [mul_smul, two_smul]
        abel
      have hnorm : ‖(x + r • e0) - (x - r • e0)‖ = 2 * r := by
        rw [hdiff, norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos (by linarith)]
        ring
      have htri : ‖(x + r • e0) - (x - r • e0)‖ ≤ ‖x + r • e0‖ + ‖x - r • e0‖ :=
        norm_sub_le _ _
      linarith
    have hinf : inflate r (erode r M) = ∅ := by
      simp [inflate, herode]
    rw [hinf] at h2
    have hm := half_e0_mem_M
    rw [← h2] at hm
    exact hm
