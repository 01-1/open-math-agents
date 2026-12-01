import OMAStatements.S_mo_473264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro n k h hanti pos j l hjl A B hA hB hcard σ hσ
  apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range (h j))
  · simpa using hcard
  · intro x hx
    have hc : (pos x).1 = (pos (σ.symm x)).1 := by simpa using hσ (σ.symm x)
    apply Finset.mem_range.mpr
    apply lt_of_lt_of_le (pos (σ.symm x)).2.isLt
    rw [← hc]
    rcases Finset.mem_union.mp hx with ha | hb
    · simp [hA x ha]
    · rw [hB x hb]
      exact hanti (show j ≤ l from Fin.le_def.mpr (by omega))
