import OMAStatements.S_mo_204740

open Filter Submodule
open scoped ENNReal Topology

namespace OrthogonalIntersection

abbrev S := lp (fun _ : ℕ => ℝ) 2
abbrev H := WithLp 2 (S × S)

noncomputable def weights : S := by
  have h : Memℓp (fun i : ℕ => ((1 / 2 : ℝ) ^ i)) 1 := by
    apply memℓp_gen
    have geo := summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using geo
  exact ⟨_, h.of_exponent_ge (by norm_num)⟩

theorem weights_apply (i : ℕ) : weights i = (1 / 2 : ℝ) ^ i := rfl

theorem weights_ne_zero (i : ℕ) : weights i ≠ 0 := by
  rw [weights_apply]
  positivity

noncomputable def constraint (i : ℕ) : H →L[ℝ] ℝ :=
  let coord := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
  coord.comp (WithLp.sndL 2 ℝ S S) - weights i • coord.comp (WithLp.fstL 2 ℝ S S)

noncomputable def horizontal : Submodule ℝ H :=
  (WithLp.sndL 2 ℝ S S).toLinearMap.ker

noncomputable def graph : Submodule ℝ H :=
  ⨅ i, (constraint i).toLinearMap.ker

theorem horizontalClosed : IsClosed (horizontal : Set H) :=
  (WithLp.sndL 2 ℝ S S).isClosed_ker

theorem graphClosed : IsClosed (graph : Set H) := by
  rw [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => (constraint i).isClosed_ker

noncomputable def vertical : S →L[ℝ] H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ S S).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ S S)

theorem singleInSum (i : ℕ) : vertical (lp.single 2 i (weights i)) ∈ horizontal ⊔ graph := by
  let x : S := lp.single 2 i (1 : ℝ)
  let y : S := lp.single 2 i (weights i)
  refine Submodule.mem_sup.mpr ⟨WithLp.toLp 2 (-x, 0), ?_, WithLp.toLp 2 (x, y), ?_, ?_⟩
  · rfl
  · refine (Submodule.mem_iInf _).2 fun j => ?_
    change y j - weights j * x j = 0
    by_cases h : j = i
    · subst j
      simp [x, y]
    · simp [x, y, Pi.single_eq_of_ne h]
  · change WithLp.toLp 2 (-x, 0) + WithLp.toLp 2 (x, y) = WithLp.toLp 2 (0, y)
    apply (WithLp.equiv 2 (S × S)).injective
    change (-x + x, 0 + y) = (0, y)
    simp

theorem verticalNotInSum : vertical weights ∉ horizontal ⊔ graph := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
  have hxzero : x.snd = 0 := hx
  have hysnd : y.snd = weights := by
    have h := congrArg WithLp.snd hxy
    change x.snd + y.snd = weights at h
    simpa [hxzero] using h
  have hf (i : ℕ) : y.fst i = 1 := by
    have hi := (Submodule.mem_iInf _).mp hy i
    change y.snd i - weights i * y.fst i = 0 at hi
    rw [hysnd, sub_eq_zero] at hi
    apply mul_left_cancel₀ (weights_ne_zero i)
    simpa using hi.symm
  have hsum : Summable (fun _ : ℕ => (1 : ℝ)) := by
    simpa [hf] using (lp.memℓp y.fst).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

theorem sumNotClosed : ¬ IsClosed ((horizontal ⊔ graph : Submodule ℝ H) : Set H) := by
  intro hClosed
  apply verticalNotInSum
  have hSummed := vertical.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) weights)
  apply hClosed.mem_of_tendsto hSummed
  exact Eventually.of_forall fun t =>
    (horizontal ⊔ graph : Submodule ℝ H).sum_mem fun i _ => singleInSum i

end OrthogonalIntersection

open OrthogonalIntersection in
theorem OMA.solution : type_of% @OMA.S_mo_204740.main := by
  intro claim
  let K : Fin 2 → Submodule ℝ H := ![horizontalᗮ, graphᗮ]
  have closed (i : Fin 2) : IsClosed (K i : Set H) := by
    fin_cases i
    · exact horizontal.isClosed_orthogonal
    · exact graph.isClosed_orthogonal
  have h := claim H 2 K closed
  have hH : horizontalᗮᗮ = horizontal :=
    horizontal.orthogonal_orthogonal_eq_closure.trans horizontalClosed.submodule_topologicalClosure_eq
  have hG : graphᗮᗮ = graph :=
    graph.orthogonal_orthogonal_eq_closure.trans graphClosed.submodule_topologicalClosure_eq
  have equality : (⨆ i, (K i)ᗮ) = horizontal ⊔ graph := by
    apply le_antisymm
    · apply iSup_le
      intro i
      fin_cases i
      · change horizontalᗮᗮ ≤ horizontal ⊔ graph
        rw [hH]
        exact le_sup_left
      · change graphᗮᗮ ≤ horizontal ⊔ graph
        rw [hG]
        exact le_sup_right
    · apply sup_le
      · rw [← hH]
        exact le_iSup (fun i : Fin 2 => (K i)ᗮ) 0
      · rw [← hG]
        exact le_iSup (fun i : Fin 2 => (K i)ᗮ) 1
  rw [equality] at h
  apply sumNotClosed
  rw [← h]
  exact (⨅ i, K i).isClosed_orthogonal
