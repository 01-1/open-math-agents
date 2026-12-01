import OMAStatements.S_mo_116687

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  by_cases h : a = b
  · subst b
    have he : (univ.filter fun x : ZMod p => a - x = 0 ∧ a - x = 0) = {a} := by
      ext x
      simp [sub_eq_zero, eq_comm]
    rw [he, card_singleton, if_pos rfl]
  · have he : (univ.filter fun x : ZMod p => a - x = 0 ∧ b - x = 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [mem_filter, mem_univ, true_and, sub_eq_zero] at hx
      exact h (hx.1.trans hx.2.symm)
    simp [he, h]
