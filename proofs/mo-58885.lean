import OMAStatements.S_mo_58885
import Mathlib
open OMA.S_mo_58885
private theorem leglen (a b : Plane) : len (leg a b) = edist a b := by
  apply le_antisymm
  · unfold len eVariationOn
    apply iSup_le
    intro q
    let x : ℕ → ℝ := fun i => (q.2.val i).val
    have hm : Monotone x := fun i j hij => q.2.property.1 hij
    have hstep (i : ℕ) :
        edist (leg a b (q.2.val (i+1))) (leg a b (q.2.val i)) =
          ENNReal.ofReal ((x (i+1)-x i)*‖b-a‖) := by
      rw [edist_dist, dist_eq_norm]
      congr 1
      change ‖(a + x (i+1) • (b-a)) - (a + x i • (b-a))‖ = _
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))]
    simp_rw [hstep]
    have hsum (k : ℕ) :
        (∑ i ∈ Finset.range k,
          ENNReal.ofReal ((x (i+1)-x i)*‖b-a‖)) =
          ENNReal.ofReal ((x k-x 0)*‖b-a‖) := by
      induction k with
      | zero => simp [sub_self]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add]
        · congr 1
          ring
        · exact mul_nonneg (sub_nonneg.mpr (hm (Nat.zero_le k))) (norm_nonneg _)
        · exact mul_nonneg (sub_nonneg.mpr (hm (Nat.le_succ k))) (norm_nonneg _)
    rw [hsum, edist_comm, edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_left (norm_nonneg _)
    have h₁ : x q.1 ≤ 1 := (q.2.val q.1).property.2
    have h₀ : 0 ≤ x 0 := (q.2.val 0).property.1
    linarith
  · have h := eVariationOn.edist_le (leg a b)
      (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I))
    simpa [leg, len, add_comm] using h

theorem OMA.solution : type_of% @OMA.S_mo_58885.main := by
  intro A B n hn p hp0 hpn
  refine ⟨?_, Finset.sum_congr rfl (fun i _ => leglen _ _), ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · unfold leg
      fun_prop
    · simp [leg]
    · simp [leg, add_comm]
  · intro f hf
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨_, h0, h1⟩ := hf i (Finset.mem_range.mp hi)
    rw [← h0, ← h1]
    exact eVariationOn.edist_le _ (Set.mem_univ _) (Set.mem_univ _)
