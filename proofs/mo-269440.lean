import OMAStatements.S_mo_269440
import Mathlib
open MeasureTheory Set OMA.S_mo_269440

theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  let w : ℝ → ℝ := fun _ => 1
  let u : ℝ → ℝ := fun t => if t = 1/2 then 0 else 1
  have he : u =ᵐ[volume] w := by
    have h : ∀ᵐ t : ℝ, t ≠ 1/2 := by simp [ae_iff]
    filter_upwards [h] with t ht using if_neg ht
  have hr : u =ᵐ[volume.restrict horizon] w := ae_restrict_of_ae he
  have hw : admissible w := by
    constructor
    · exact integrableOn_const (s := Icc (0:ℝ) 1) (μ := volume) (by simp [Real.volume_Icc])
    · intro t ht; norm_num [w]
  have hu : admissible u := by
    constructor
    · exact hw.1.congr hr.symm
    · intro t ht; by_cases h : t = 1/2 <;> norm_num [u,h]
  have hs (t : ℝ) : state u t = state w t := integral_congr_ae (ae_restrict_of_ae he)
  have how : optimal w := by
    refine ⟨hw, fun v hv => integral_mono_ae hv.1 hw.1 ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet horizon from measurableSet_Icc)] with t ht using (hv.2 t ht).2
  have hm (t : ℝ) : maximizes w t := fun _ h => h.2
  refine ⟨u,w,⟨hu,fun v hv => (how.2 v hv).trans_eq (hs 1).symm⟩,how, fun t _ => hs t, ?_, ⟨1/2, by norm_num, ?_⟩, fun t _ => hm t⟩
  · filter_upwards [hr] with t ht
    intro v hv
    exact (hm t v hv).trans_eq ht.symm
  · intro h
    have := h 1 (by norm_num)
    norm_num [u] at this
