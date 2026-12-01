import OMAStatements.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  classical
  intro X G K _ _ _ _
  let R := MulAction.orbitRel G X
  let S := MulAction.orbitRel K (Quotient R)
  let q (x : X) : Quotient S := Quotient.mk S (Quotient.mk R x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {g | ∀ x, q (g x) = q x}
      one_mem' := fun _ => rfl
      mul_mem' := by
        intro g h hg hh x
        exact (hg (h x)).trans (hh x)
      inv_mem' := by
        intro g hg x
        have e : q (g (g⁻¹ x)) = q (g⁻¹ x) := hg (g⁻¹ x)
        simpa using e.symm }
  refine ⟨H, fun x y => ?_⟩
  change (∃ h : H, (h.val : Equiv.Perm X) x = y) ↔ q x = q y
  constructor
  · rintro ⟨g, rfl⟩
    exact (g.property x).symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, Equiv.swap_apply_left x y⟩
    change ∀ z, q (Equiv.swap x y z) = q z
    intro z
    by_cases hx : z = x
    · subst z
      rw [Equiv.swap_apply_left, hxy]
    by_cases hy : z = y
    · subst z
      rw [Equiv.swap_apply_right, hxy]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
