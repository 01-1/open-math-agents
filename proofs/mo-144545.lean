import OMAStatements.S_mo_144545

theorem OMA.solution : type_of% @OMA.S_mo_144545.main := by
  intro H
  haveI : Fact (1 < 4) := ⟨by norm_num⟩
  haveI : IsLocalRing (ZMod 4) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    have key : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ (∃ b, (1 - a) * b = 1) := by decide
    rcases key a with ⟨b, h⟩ | ⟨b, h⟩
    · exact Or.inl (IsUnit.of_mul_eq_one b h)
    · exact Or.inr (IsUnit.of_mul_eq_one b h)
  obtain ⟨k, hk, n, a, φ, -⟩ := H (ZMod 4)
  let ψ : k →+* ZMod 4 := φ.comp ((Ideal.Quotient.mk _).comp MvPolynomial.C)
  have h4 : ψ 4 = 0 := by
    rw [map_ofNat]
    try decide
  have h4' : (4 : k) = 0 := ψ.injective (by rw [h4, map_zero])
  have h2' : (2 : k) = 0 := by
    have : (2 : k) * 2 = 0 := by rw [← h4']; norm_num
    exact mul_self_eq_zero.mp this
  have h2 : ψ 2 = 0 := by rw [h2', map_zero]
  rw [map_ofNat] at h2
  exact absurd h2 (by decide)
