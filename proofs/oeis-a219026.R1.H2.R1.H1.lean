import OMAReductions.R_oeis_a219026_R1_H2_R1
import Mathlib


/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a219026_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n <;> first
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨151, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨127, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨101, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨139, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨107, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨197, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨157, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨113, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨109, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨257, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨241, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨271, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨181, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨83, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨277, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨179, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨59, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (exfalso; revert h1; decide)
