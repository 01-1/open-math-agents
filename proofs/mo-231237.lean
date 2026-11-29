import OMAStatements.S_mo_231237
import Mathlib
open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Counterexample
noncomputable def μ : Measure ℝ := Measure.map (fun q : ℚ => (q : ℝ)) Measure.count

lemma embedding : MeasurableEmbedding (fun q : ℚ => (q : ℝ)) where
  injective := Rat.cast_injective
  measurable := measurable_of_countable _
  measurableSet_image' := by
    intro s hs
    exact (Set.to_countable s).image _ |>.measurableSet

instance : SigmaFinite μ := embedding.sigmaFinite_map

lemma interval_top (x h : ℝ) (hh : 0 < h) : μ (Ico x (x + h)) = ∞ := by
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show x < x + h by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hb
  have hab : a < b := by exact_mod_cast hb1
  have hinf : ((fun q : ℚ => (q : ℝ)) ⁻¹' Ico x (x + h)).Infinite := by
    apply (Set.Ioo_infinite hab).mono
    intro q hq
    have hqa : (a : ℝ) < q := by exact_mod_cast hq.1
    have hqb : (q : ℝ) < b := by exact_mod_cast hq.2
    exact ⟨(lt_trans ha hqa).le, lt_trans hqb hb2⟩
  rw [μ, Measure.map_apply embedding.measurable measurableSet_Ico]
  exact Measure.count_apply_infinite hinf

lemma measure_ne : μ ≠ 0 := by
  intro h
  have htop := interval_top 0 1 (by norm_num)
  rw [h] at htop
  simp at htop

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231237.main) := by
  intro h
  letI : NeZero μ := ⟨measure_ne⟩
  have hall := h μ μ inferInstance inferInstance (Measure.AbsolutelyContinuous.rfl)
  obtain ⟨x, hx, hd⟩ := (hall.and (Measure.rnDeriv_self μ)).exists
  have hz : (fun h : ℝ => μ (Ico x (x + h)) / μ (Ico x (x + h))) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [interval_top x h hh]
    simp
  have ht : Tendsto (fun h : ℝ => μ (Ico x (x + h)) / μ (Ico x (x + h)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hz.symm
  have hx' : Tendsto (fun h : ℝ => μ (Ico x (x + h)) / μ (Ico x (x + h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by simpa [hd] using hx
  exact zero_ne_one (tendsto_nhds_unique ht hx')