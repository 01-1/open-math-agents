import OMAStatements.S_mo_474344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hint
  have hadd := hT.add_apply
  have hcomm : (∫ σ in (0:ℝ)..s, T t (T (s - σ) (f σ))) = T t (∫ σ in (0:ℝ)..s, T (s - σ) (f σ)) :=
    ContinuousLinearMap.intervalIntegral_comp_comm (T t) hint
  refine ⟨hcomm, ?_⟩
  intro u hu
  obtain ⟨hI1, hu1⟩ := hu (t + s) ⟨by linarith, le_rfl⟩
  obtain ⟨hI2, hu2⟩ := hu s ⟨hs, by linarith⟩
  have hI3 : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) MeasureTheory.volume 0 s :=
    hI1.mono_set (by
      rw [Set.uIcc_of_le hs, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hI4 : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) MeasureTheory.volume s (t + s) :=
    hI1.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc hs le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI3 hI4
  have e1 : (∫ σ in (0:ℝ)..s, T (t + s - σ) (f σ)) = ∫ σ in (0:ℝ)..s, T t (T (s - σ) (f σ)) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hs] at hσ
    simp only
    rw [← hadd t (s - σ) ht (by linarith [hσ.2])]
    congr 2
    ring
  have key : ∀ g : ℝ → X, (∫ σ in s..(t + s), g σ) = ∫ τ in (0:ℝ)..t, g (s + τ) := by
    intro g
    rw [add_comm t s, intervalIntegral.integral_comp_add_left g s]
    simp
  have e2 : (∫ σ in s..(t + s), T (t + s - σ) (f σ)) = ∫ τ in (0:ℝ)..t, T (t - τ) (f (s + τ)) := by
    rw [key (fun σ => T (t + s - σ) (f σ))]
    apply intervalIntegral.integral_congr
    intro τ _
    simp only
    congr 2
    ring
  rw [hu1, ← hsplit, e1, e2, hu2, map_add, ← hcomm, add_assoc, hadd t s ht hs]
