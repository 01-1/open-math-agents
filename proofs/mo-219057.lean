import OMAStatements.S_mo_219057
import Mathlib
open OMA.S_mo_219057
private theorem scan_spec {α : Type*} (t : α → Bool) (rs : List α) : ((scan t rs).1 = true ↔ ∀ r ∈ rs, t r = true) ∧ (scan t rs).2 ≤ rs.length := by
  induction rs with
  | nil => simp [scan]
  | cons a rs ih => cases ht : t a <;> simp [scan, ht, ih.1, ih.2]

theorem OMA.solution : type_of% @OMA.S_mo_219057.main := by
  intro n rows x
  dsimp only
  refine ⟨(scan_spec _ _).1.trans ?_, (scan_spec _ _).2⟩
  simp only [Set.mem_iInter, List.mem_toFinset, Set.mem_ofPred_eq, decide_eq_true_eq]
