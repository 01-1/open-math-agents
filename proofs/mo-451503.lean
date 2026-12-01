import OMAStatements.S_mo_451503

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have key : ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, hsq]
    field_simp
  refine ⟨?_, ⟨fun _ => c / Real.sqrt n, fun _ => rfl, key⟩⟩
  intro x hx
  rw [← key]
  apply Finset.sum_le_sum
  intro i _
  have h0 : 0 ≤ c / Real.sqrt n := div_nonneg hc hs.le
  exact pow_le_pow_left₀ h0 (hx i) 2
