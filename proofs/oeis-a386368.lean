import OMAStatements.S_oeis_a386368
import Mathlib

-- Problem: oeis-a386368, the recurrence conjectured in the OEIS entry fails at n = 3
-- Upstream: formal-conjectures statements/oeis-a386368.lean:0 (declaration OMA.S_oeis_a386368.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: this is a boundary remark, not a result about the sequence. The
-- statement says that the recurrence listed in the OEIS entry as a conjecture of R. J. Mathar
-- (2025) does not hold for all n >= 3, and the statement file already names the counterexample
-- n = 3. The proof just evaluates a(0..3) = 0, 1, 16, 246 and the left side at n = 3. Whether the
-- recurrence holds from n = 4 on is NOT addressed here. Nothing new is claimed.

namespace OMA.A386368

theorem vals : OMA.S_oeis_a386368.a 0 = 0 ∧ OMA.S_oeis_a386368.a 1 = 1 ∧
    OMA.S_oeis_a386368.a 2 = 16 ∧ OMA.S_oeis_a386368.a 3 = 246 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end OMA.A386368

theorem OMA.solution : type_of% @OMA.S_oeis_a386368.main := by
  intro h
  have h3 := h 3 (le_refl 3)
  obtain ⟨v0, v1, v2, v3⟩ := OMA.A386368.vals
  have e2 : 3 - 1 = 2 := rfl
  have e1 : 3 - 2 = 1 := rfl
  have e0 : 3 - 3 = 0 := rfl
  rw [e2, e1, e0, v0, v1, v2, v3] at h3
  norm_num at h3
