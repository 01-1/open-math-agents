import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1
import Mathlib

/-! Each `i ≤ 3000` is settled by a small prime witness `r` (tried in order of how often it applies);
primality is checked by `norm_num`. Shortened by @borkchop from the explicit table of the original proof. -/

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1.H1 := by
  intro i hN
  interval_cases i <;> first
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨31, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨37, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨43, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨61, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨47, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨67, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨59, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨71, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨2, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨79, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨73, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨101, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨149, ?_, ?_⟩ <;> norm_num <;> done)
