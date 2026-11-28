import OMAStatements.S_mo_18633
import Mathlib

open CategoryTheory Limits AlgebraicGeometry

universe u

theorem OMA.solution : type_of% @OMA.S_mo_18633.main := by
  intro X
  have h : OMA.S_mo_18633.HasAffineIntersections X ↔
      IsAffineHom (pullback.diagonal (terminal.from X)) := by
    constructor
    · intro h
      apply isAffineHom_diagonal_iff.mpr
      intro U hU V hV W hW hVa hWa
      exact h V W hVa hWa
    · intro h
      letI := h
      intro U V hU hV
      exact hU.inf hV
  refine ⟨?_, h⟩
  intro hsep
  letI := hsep
  apply h.mpr
  infer_instance