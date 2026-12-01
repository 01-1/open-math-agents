import OMAStatements.S_mo_301425
import Mathlib

open scoped ENNReal NNReal
open OMA.S_mo_301425

private theorem bounds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p : unitInterval → X) (q : unitInterval → Y) (c C : ℝ≥0)
    (h : ∀ i j, c * edist (p i) (p j) ≤ edist (q i) (q j) ∧ edist (q i) (q j) ≤ C * edist (p i) (p j))
    (hp : eVariationOn p Set.univ ≠ ⊤) : eVariationOn q Set.univ ≠ ⊤ ∧
    (c : ℝ) * len p ≤ len q ∧ len q ≤ (C : ℝ) * len p := by
  have hu : eVariationOn q Set.univ ≤ C * eVariationOn p Set.univ := by
    unfold eVariationOn
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro P
    apply le_iSup_of_le P
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h _ _).2
  have hl : c * eVariationOn p Set.univ ≤ eVariationOn q Set.univ := by
    unfold eVariationOn
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro P
    apply le_iSup_of_le P
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h _ _).1
  have hfin := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) hp
  have hq := ne_top_of_le_ne_top hfin hu
  refine ⟨hq, ?_, ?_⟩
  · simpa [len, ENNReal.toReal_mul] using ENNReal.toReal_mono hq hl
  · simpa [len, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hu

theorem OMA.solution : type_of% @OMA.S_mo_301425.main := by
  intro n M f _ _ c C hc hcC h p q _ _ pm qm hp hq hpos
  obtain ⟨pf, pl, pu⟩ := bounds p (f ∘ p) c C (fun i j => h _ (pm i) _ (pm j)) hp
  obtain ⟨qf, ql, qu⟩ := bounds q (f ∘ q) c C (fun i j => h _ (qm i) _ (qm j)) hq
  have cpos : 0 < (c : ℝ) := by exact_mod_cast hc
  have dpos := mul_pos cpos hpos
  have ipos := lt_of_lt_of_le dpos ql
  refine ⟨pf, qf, ipos, ?_, ?_⟩
  · rw [div_mul_div_comm]
    exact div_le_div₀ ENNReal.toReal_nonneg pl ipos qu
  · rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg C.coe_nonneg ENNReal.toReal_nonneg) pu dpos ql
