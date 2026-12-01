import OMAStatements.S_mo_118847
import Mathlib

open OMA.S_mo_118847

private theorem fails (T : ℝ) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ dist₂ (fun _ => 0) g < δ ∧
      dist₂ (evolution T (fun _ => 0) T) (evolution T g T) = 1 := by
  let a := min (1:ℝ) (δ^2/2)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : a < δ^2 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith [sq_pos_of_pos hδ])
  let g := fun x : ℝ => max 0 (1 - x/a)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hc : Continuous (fun x => (g x)^2) := hg.pow 2
  have hright : (∫ x in a..1, (g x)^2) = 0 := by
    calc
      _ = ∫ _x in a..(1:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le ha1] at hx
        have h : 1 ≤ x / a := (le_div_iff₀ ha).2 (by simpa using hx.1)
        simp [g, max_eq_left (show 1-x/a ≤ 0 by linarith)]
      _ = 0 := by simp
  have hleft : (∫ x in (0:ℝ)..a, (g x)^2) ≤ a := by
    calc
      _ ≤ ∫ _x in (0:ℝ)..a, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on ha.le (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro x hx
        have h : 0 ≤ x/a := div_nonneg hx.1 ha.le
        have hu : g x ≤ 1 := max_le (by norm_num) (by linarith)
        have hl : 0 ≤ g x := le_max_left _ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hl zero_le_one)]
      _ = a := by simp
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)
  change (∫ x in (0:ℝ)..a, (g x)^2) + (∫ x in a..1, (g x)^2) = _ at hsum
  rw [hright, add_zero] at hsum
  refine ⟨g, hg, ?_, ?_⟩
  · simp only [dist₂, zero_sub, neg_sq]
    apply (Real.sqrt_lt' hδ).2
    exact lt_of_le_of_lt (hsum ▸ hleft) had
  · simp [dist₂, evolution, g]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118847.main) := by
  intro H
  obtain ⟨δ,hδ,h⟩ := H 1 (by norm_num) (fun _ => 0) continuousOn_const 1 (by norm_num)
  obtain ⟨g,hg,hin,hout⟩ := fails 1 (by norm_num) δ hδ
  have bad := h g hg.continuousOn hin 1 ⟨by norm_num, le_rfl⟩
  linarith
