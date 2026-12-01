import OMAStatements.S_mo_326294
import Mathlib
open MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_326294
theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d hd R hR p hp hp' f hf
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  have hD := Lp.dense_hasCompactSupport_contDiff (E := X d) (F := Y d R) (μ := volume) hp'.ne
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hD (hf.toLp f))
  change ∀ n, ∃ g : X d → Y d R, (u n : X d → Y d R) =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g at hu
  choose g heq hc hs using hu
  refine ⟨g, fun n => ⟨hs n, hc n⟩, ?_⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm u f hf).mp hlim).congr
  intro n
  exact eLpNorm_congr_ae ((heq n).sub (EventuallyEq.rfl : f =ᵐ[volume] f))
