import OMAStatements.S_mo_262555
import Mathlib
open OMA.S_mo_262555
private def v : List (ℚ × ℚ × ℚ) := [(13,43,11),(7,97,23),(53,19,37),(31,59,41),(83,71,17),(67,29,47)]
private def xyz (a : Fin 27) : ℚ × ℚ × ℚ := let s := v.sum; let f := fun (i : Nat) => (3 : ℕ) • v[i]!; if a.val < 6 then f a.val else if a.val < 12 then f (a.val-6) - s else s - f (edge a).1 - f (edge a).2
private def pt (a : Fin 27) : ℚ × ℚ := let t := xyz a; (t.1/t.2.2,t.2.1/t.2.2)
private instance (a b c : Fin 27) : Decidable (block a b c) := by unfold block disj; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ a b c : Fin 27, a < b → b < c → (area (pt a) (pt b) (pt c) = 0 ↔ block a b c) := by decide +kernel
private theorem inj : ∀ a b, pt a = pt b → a = b := by decide +kernel
theorem OMA.solution : type_of% @OMA.S_mo_262555.main := by
  refine ⟨fun a => ((pt a).1, (pt a).2), ?_, ?_⟩
  · intro a b h
    apply inj
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      change ((pt a).1 : ℝ) = ((pt b).1 : ℝ) at h'
      exact_mod_cast h'
    · have h' := congrArg Prod.snd h
      change ((pt a).2 : ℝ) = ((pt b).2 : ℝ) at h'
      exact_mod_cast h'
  · intro a b c hab hbc
    rw [← checked a b c hab hbc]
    unfold area
    push_cast
    norm_cast
