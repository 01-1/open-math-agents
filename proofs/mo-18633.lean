import OMAStatements.S_mo_18633

open CategoryTheory Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_18633.main := fun X =>
  have h : OMA.S_mo_18633.HasAffineIntersections X ↔
      IsAffineHom (pullback.diagonal (terminal.from X)) :=
    ⟨fun h => isAffineHom_diagonal_iff.2 fun _ _ _ _ _ _ => h _ _,
      fun h _ _ hU hV => by have := h; exact hU.inf hV⟩
  ⟨fun hsep => by have := hsep; exact h.2 inferInstance, h⟩
