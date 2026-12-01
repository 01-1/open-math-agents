import OMAStatements.S_mo_107876
import Mathlib

private abbrev X := AddCircle (1 : ℝ)
private def G := Multiplicative X
private noncomputable instance : Group G := inferInstanceAs (Group (Multiplicative X))
private instance : TopologicalSpace G := ⊥
private instance : DiscreteTopology G := ⟨rfl⟩
private noncomputable instance : MulAction G X where
  smul g x := (Multiplicative.toAdd (g : Multiplicative X)) + x
  one_smul := by intro x; exact zero_add x
  mul_smul := by intro a b x; exact add_assoc _ _ _
private instance : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const.add continuous_id⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  haveI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.equivIco (1 : ℝ) (0 : ℝ)
  have hu : ¬ Countable X := by
    intro hc
    have hc' := Cardinal.mk_le_aleph0_iff.mpr (Countable.of_equiv X e)
    rw [Cardinal.mk_Ico_real (by norm_num)] at hc'
    exact Cardinal.aleph0_lt_continuum.not_ge hc'
  haveI : Uncountable X := not_countable_iff.mp hu
  haveI : SigmaCompactSpace G := h G X (by
    intro x y hxy
    refine ⟨dist x y, dist_pos.mpr hxy, ?_⟩
    intro g
    exact le_of_eq (dist_add_left (Multiplicative.toAdd (g : Multiplicative X)) x y).symm)
  obtain ⟨K, hK, hU⟩ := isSigmaCompact_univ (X := G)
  have hc : (Set.univ : Set G).Countable := hU ▸ Set.countable_iUnion fun n => (isCompact_iff_finite.mp (hK n)).countable
  exact hu (Set.countable_univ_iff.mp hc : Countable G)
