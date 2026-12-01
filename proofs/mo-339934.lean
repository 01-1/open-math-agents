import OMAStatements.S_mo_339934
import Mathlib
open MeasureTheory Set OMA.S_mo_339934
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
private lemma shift (c : ℝ) (f : E) : ContinuousMap.const I c + f ∈ nd ↔ f ∈ nd := by
  constructor
  · intro h x ⟨g, hg, hd⟩
    apply h x
    exact ⟨fun t => g t + c, fun y => by simp [hg, add_comm], hd.add_const c⟩
  · intro h x ⟨g, hg, hd⟩
    apply h x
    exact ⟨fun t => g t - c, fun y => by simp [hg], hd.sub_const c⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339934.main) := by
  rintro ⟨μ, hμ, hm, hone⟩
  letI := hμ
  let z : I := ⟨0, by norm_num⟩
  let A (k : ℤ) : Set E := nd ∩ (fun f : E => f z) ⁻¹' {t : ℝ | ⌊t⌋ = k}
  have meas (k : ℤ) : MeasurableSet (A k) := by
    have h : Continuous (fun f : E => f z) := by fun_prop
    exact hm.inter ((measurableSet_singleton k).preimage (Int.measurable_floor.comp h.measurable))
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun f hi hj => hij (hi.2.symm.trans hj.2))
  have cover : (⋃ k, A k) = nd := by
    ext f
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => hk.1, fun h => ⟨⌊f z⌋, h, rfl⟩⟩
  have eqm (k : ℤ) : μ (A k) = μ (A 0) := by
    rw [← measure_preimage_add μ (ContinuousMap.const I (k : ℝ)) (A k)]
    congr 1
    ext f
    change (ContinuousMap.const I (k : ℝ) + f ∈ nd ∧ ⌊(k : ℝ) + f z⌋ = k) ↔ (f ∈ nd ∧ ⌊f z⌋ = 0)
    rw [shift, add_comm (k : ℝ), Int.floor_add_intCast]
    simp
  have he := measure_iUnion (μ := μ) disj meas
  rw [cover, hone] at he
  simp only [eqm] at he
  by_cases h : μ (A 0) = 0
  · simp [h] at he
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at he
    norm_num at he
