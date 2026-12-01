import OMAStatements.S_mo_424611
import Mathlib
open MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω m P hp n hn r hr G law h
  obtain ⟨clock,c,hc⟩ := h
  have he : {ω | G 0 ω = 0} =ᵐ[P] {ω | G 1 ω = 0} := by
    filter_upwards [hc] with ω hω
    obtain ⟨s,hs⟩ := hω.1 0
    obtain ⟨t,ht⟩ := hω.1 1
    have h := (hω.2 s).trans (hω.2 t).symm
    rw [hs,ht] at h
    change (G 0 ω = 0) = (G 1 ω = 0)
    rw [Nat.add_left_cancel h]
  have hm := measure_congr he
  rw [law 0 0, law 1 0] at hm
  simp at hm
  have hl : ENNReal.ofReal (Real.exp (-r)) < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  exact (ne_of_lt hl) hm.symm
