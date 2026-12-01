import OMAStatements.S_mo_282899

open Metric Set OMA.S_mo_282899

theorem OMA.solution : type_of% @OMA.S_mo_282899.main := by
  classical
  intro n ι _ u r
  dsimp
  let S : Set (Space n) := ⋂ i, closedBall (u i) (r i)
  change S.Nonempty → _
  intro hS
  let i : ι := Classical.choice inferInstance
  have hcompact : IsCompact S :=
    (isCompact_closedBall (u i) (r i)).of_isClosed_subset
      (isClosed_iInter fun _ => isClosed_closedBall) (iInter_subset _ i)
  have hmax (c : Space n) : ∃ x ∈ S, radius S c = dist x c ∧ ∀ y ∈ S, dist y c ≤ radius S c := by
    obtain ⟨x, hx, hxc⟩ := hcompact.exists_isMaxOn hS
      ((continuous_id.dist continuous_const : Continuous fun x : Space n => dist x c).continuousOn)
    have he : radius S c = dist x c := by
      apply IsGreatest.csSup_eq
      exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hxc hy⟩
    exact ⟨x, hx, he, fun y hy => he ▸ hxc hy⟩
  have hb (c : Space n) (x : Space n) (hx : x ∈ S) : dist x c ≤ radius S c :=
    Exists.elim (hmax c) fun _ h => h.2.2 x hx
  have hbound (c d : Space n) : radius S c ≤ radius S d + dist c d := by
    obtain ⟨x, hx, he, _⟩ := hmax c
    rw [he]
    calc
      dist x c ≤ dist x d + dist d c := dist_triangle _ _ _
      _ ≤ radius S d + dist c d := by rw [dist_comm d c]; exact add_le_add (hb d x hx) le_rfl
  have hL : LipschitzWith 1 (radius S) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · linarith [hbound d c, dist_comm d c]
    · linarith [hbound c d]
  refine ⟨?_, hL, ?_⟩
  · intro c
    obtain ⟨x, hx, he, _⟩ := hmax c
    refine ⟨x, hx, he, fun R => ⟨fun h => he ▸ h hx, fun h y hy => (hb c y hy).trans h⟩⟩
  obtain ⟨x₀, hx₀⟩ := hS
  let K : Set (Space n) := {c | radius S c ≤ radius S x₀}
  have hxK : x₀ ∈ K := by
    change radius S x₀ ≤ radius S x₀
    exact le_rfl
  have hK : IsCompact K :=
    (isCompact_closedBall x₀ (radius S x₀)).of_isClosed_subset
      (isClosed_le hL.continuous continuous_const)
      (fun c hc => by
        change dist c x₀ ≤ radius S x₀
        rw [dist_comm]
        exact (hb c x₀ hx₀).trans hc)
  obtain ⟨c, hc, hmin⟩ := hK.exists_isMinOn ⟨x₀, hxK⟩ hL.continuous.continuousOn
  have hm (z : Space n) : radius S c ≤ radius S z := by
    by_cases hz : z ∈ K
    · exact hmin hz
    · exact (hmin hxK).trans
        (le_of_not_ge (show ¬ radius S z ≤ radius S x₀ from hz))
  have hi : radius S c = sInf (range (radius S)) :=
    (show IsLeast (range (radius S)) (radius S c) from
      ⟨mem_range_self _, by rintro _ ⟨z, rfl⟩; exact hm z⟩).csInf_eq.symm
  refine ⟨c, hi, fun d hd => ?_⟩
  have he : radius S d = radius S c := hd.trans hi.symm
  let m := midpoint ℝ c d
  obtain ⟨x, hx, hx', _⟩ := hmax m
  have hxc := hb c x hx
  have hxd : dist x d ≤ radius S c := he ▸ hb d x hx
  have hxm : radius S c ≤ dist x m := hx' ▸ hm m
  have hcs := pow_le_pow_left₀ (dist_nonneg (x := x) (y := c)) hxc 2
  have hds := pow_le_pow_left₀ (dist_nonneg (x := x) (y := d)) hxd 2
  have hms := pow_le_pow_left₀ ((dist_nonneg (x := x) (y := c)).trans hxc) hxm 2
  have hpar := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq x c d
  have hzero : dist c d = 0 := by
    change _ = 2 * (dist x m ^ 2 + (dist c d / 2) ^ 2) at hpar
    have hz : dist c d ^ 2 ≤ 0 := by nlinarith only [hcs, hds, hms, hpar]
    exact eq_zero_of_pow_eq_zero (le_antisymm hz (sq_nonneg _))
  exact (dist_eq_zero.mp hzero).symm
