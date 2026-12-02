import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1
import Mathlib

/-! Each `n ≤ 5000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n <;> first
    | (refine ⟨2, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨4, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨6, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨1, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨8, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨10, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨12, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨14, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨18, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨16, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨9, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨24, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨20, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨22, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨30, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨15, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨26, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨28, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨32, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨34, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨46, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨36, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨21, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨60, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨48, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨40, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num <;> done)
