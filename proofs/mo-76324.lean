import OMAStatements.S_mo_76324
import Mathlib

open OMA.S_mo_76324 MeasureTheory

private theorem majority (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hs : MeasurePreserving (fun x : Plane => -x) μ μ)
    (hp : ∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → 0 < μ U)
    (a b : Plane) (hab : ‖a‖ < ‖b‖) :
    1 / 2 < μ.real {x | dist x a < dist x b} := by
  let W : Set Plane := {x | dist x a < dist x b}
  let R : Set Plane := (fun x : Plane => -x) ⁻¹' Wᶜ
  let U : Set Plane := W ∩ ((fun x : Plane => -x) ⁻¹' W)
  have hw : IsOpen W := isOpen_lt (by fun_prop) (by fun_prop)
  have hu : IsOpen U := hw.inter (hw.preimage continuous_neg)
  have hz : (0 : Plane) ∈ U := by simpa [U, W] using And.intro hab hab
  have hpos : 0 < μ.real U := ENNReal.toReal_pos (ne_of_gt (hp U hu hz)) (measure_ne_top μ U)
  have hR : μ.real R = μ.real Wᶜ := hs.measureReal_preimage hw.measurableSet.compl.nullMeasurableSet
  have hdis : Disjoint R U := by
    apply Set.disjoint_left.mpr
    intro x hx hxu
    exact hx hxu.2
  have hsub : R ⊆ W := by
    intro x hx
    change ¬ dist (-x) a < dist (-x) b at hx
    change dist x a < dist x b
    simp only [dist_eq_norm, not_lt] at hx ⊢
    have h1 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hx
    simp only [norm_sub_sq_real, inner_neg_left, norm_neg] at h1
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real]
    have h2 := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hab
    linarith
  have hle : μ.real (R ∪ U) ≤ μ.real W := measureReal_mono (Set.union_subset hsub Set.inter_subset_left)
  rw [measureReal_union hdis hu.measurableSet, hR, measureReal_compl hw.measurableSet] at hle
  change 1 / 2 < μ.real W
  have hone : μ.real Set.univ = 1 := by simp [measureReal_def]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ hs hp P _ h
  filter_upwards [h] with c hc
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => ‖c i‖)
  refine ⟨i, fun j hj => majority μ hs hp _ _ ?_⟩
  exact lt_of_le_of_ne (hi j) (fun e => hj (hc e).symm)
