import OMAStatements.S_mo_484620

/-!
Disproof. Take `p = 3`, `s` with `s^2 = -1` and `lam = 1 - s`, so `lam^2 + lam - 1 = 0` in
characteristic three; `lam ≠ 0, 1`. Take `y` with `y^2 = lam`. The point `P = (-lam, y)` lies on
`y^2 = x (x - 1) (x - lam)`, and the tangent computation gives `P + P = -P`, so `P` has order
exactly `3 = p`. It lies over `-lam = -lam^1` (`n = 1`), and its existence also shows that the
curve is ordinary (a nonzero point killed by `p`). This contradicts the claim.
-/

namespace OMA.P_mo_484620

open OMA.S_mo_484620

/-! Controls (the first two repeat the `example`s of the statement file). -/

theorem controls_equation {K : Type*} [Field K] (lam x y : K) :
    (legendre lam).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [legendre]
  constructor <;> intro h <;> linear_combination h

theorem controls_elliptic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (lam : K) :
    (legendre lam).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 1 := by
  have hΔ : (legendre lam).Δ = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, legendre]
    ring
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
  simp [h16, sub_eq_zero]

/-- The source's own datum: the points of the fibre over `lam` are 2-torsion points. -/
theorem controls_two_torsion {K : Type*} [Field K] [DecidableEq K] (lam : K)
    (P : (legendre lam).toAffine.Point) (hP : P.xRep = ![lam, 1]) : P + P = 0 := by
  cases P with
  | zero =>
    exact absurd (congrFun hP 1) (by simp [WeierstrassCurve.Affine.Point.xRep])
  | some x y h =>
    have hx : x = lam := by simpa using congrFun hP 0
    subst hx
    have hy : y = 0 := by
      have h1 := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
      simp only [legendre] at h1
      have h2 : y ^ 2 = 0 := by linear_combination h1
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (h₁ := h)
      (by simp [WeierstrassCurve.Affine.negY, legendre, hy])

section

open Polynomial

/-- The Hasse invariant of the curve in the counterexample (`p = 3`: the coefficient of `x^2` in
`x (x - 1) (x - lam)`) is nonzero, so the curve is ordinary also in the Hasse sense. -/
theorem controls_hasse {K : Type*} [Field K] (lam : K) (hl : lam ^ 2 + lam - 1 = 0) :
    ((X * (X - 1) * (X - C lam) : K[X]) ^ ((3 - 1) / 2)).coeff (3 - 1) ≠ 0 := by
  have e : (X * (X - 1) * (X - C lam) : K[X]) = X ^ 3 + C (-(1 + lam)) * X ^ 2 + C lam * X := by
    simp only [map_neg, map_add, map_one]
    ring
  have h1 : (3 - 1) / 2 = 1 := by norm_num
  have h2 : 3 - 1 = 2 := by norm_num
  rw [h1, h2, pow_one, e]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]
  norm_num
  intro h
  exact one_ne_zero (show (1 : K) = 0 by linear_combination (-lam) * h - hl)

end

/-! The computation. -/

/-- The point `(-lam, y)` is nonsingular on the Legendre curve when `lam^2 + lam - 1 = 0`,
`y^2 = lam` in characteristic three. -/
theorem nonsing {K : Type*} [Field K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 + lam - 1 = 0) (hy : y ^ 2 = lam) :
    (legendre lam).toAffine.Nonsingular (-lam) y := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hl
    exact one_ne_zero (show (1 : K) = 0 by linear_combination -hl)
  have hy0 : y ≠ 0 := by
    intro h0
    exact hlam0 (by rw [← hy, h0]; ring)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : K) = 0 by linear_combination h3 - h)
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [legendre]
    linear_combination hy + 2 * lam * hl + lam * h3
  · simp only [legendre]
    have : 2 * y ≠ 0 := mul_ne_zero h2 hy0
    simpa using this

/-- In characteristic three, with `lam^2 + lam - 1 = 0` and `y^2 = lam`, the point `(-lam, y)` of
the Legendre curve satisfies `P + P = -P`. -/
theorem double_eq_neg {K : Type*} [Field K] [DecidableEq K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 + lam - 1 = 0) (hy : y ^ 2 = lam)
    (hns : (legendre lam).toAffine.Nonsingular (-lam) y) :
    WeierstrassCurve.Affine.Point.some (-lam) y hns +
        WeierstrassCurve.Affine.Point.some (-lam) y hns =
      -WeierstrassCurve.Affine.Point.some (-lam) y hns := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hl
    exact one_ne_zero (show (1 : K) = 0 by linear_combination -hl)
  have hy0 : y ≠ 0 := by
    intro h0
    exact hlam0 (by rw [← hy, h0]; ring)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : K) = 0 by linear_combination h3 - h)
  have hne : y ≠ (legendre lam).toAffine.negY (-lam) y := by
    intro h
    simp only [WeierstrassCurve.Affine.negY, legendre] at h
    exact mul_ne_zero h2 hy0 (by linear_combination h)
  have hD : y - (legendre lam).toAffine.negY (-lam) y ≠ 0 := sub_ne_zero.mpr hne
  have hsum := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hne
  obtain ⟨L, hL⟩ : ∃ L, L = (legendre lam).toAffine.slope (-lam) (-lam) y y := ⟨_, rfl⟩
  have hLD : L * (y - (legendre lam).toAffine.negY (-lam) y) =
      3 * (-lam) ^ 2 + 2 * (legendre lam).a₂ * (-lam) + (legendre lam).a₄
        - (legendre lam).a₁ * y := by
    rw [hL, WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    exact div_mul_cancel₀ _ hD
  simp only [WeierstrassCurve.Affine.negY, legendre] at hLD
  have hLy : L * y = lam ^ 2 := by
    linear_combination 2 * hLD - (L * y - 3 * lam ^ 2 - 2 * lam) * h3
  have hL2 : L ^ 2 = lam ^ 3 := by
    refine mul_left_cancel₀ hlam0 ?_
    linear_combination (L * y + lam ^ 2) * hLy - L ^ 2 * hy
  have hx : (legendre lam).toAffine.addX (-lam) (-lam)
      ((legendre lam).toAffine.slope (-lam) (-lam) y y) = -lam := by
    rw [← hL]
    simp only [WeierstrassCurve.Affine.addX, legendre]
    linear_combination hL2 + (lam - 1) * hl + 2 * lam * h3
  have hxrep : (WeierstrassCurve.Affine.Point.some (-lam) y hns +
      WeierstrassCurve.Affine.Point.some (-lam) y hns).xRep =
        (WeierstrassCurve.Affine.Point.some (-lam) y hns).xRep := by
    rw [hsum]
    simp only [WeierstrassCurve.Affine.Point.xRep_some]
    rw [hx]
  rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hxrep with h | h
  · exfalso
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns (add_eq_left.mp h)
  · exact h

end OMA.P_mo_484620

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro h
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ZMod 3)) 3
  obtain ⟨s, hs⟩ : ∃ s : AlgebraicClosure (ZMod 3), s ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  obtain ⟨lam, hlam⟩ : ∃ lam : AlgebraicClosure (ZMod 3), lam = 1 - s := ⟨_, rfl⟩
  have hl : lam ^ 2 + lam - 1 = 0 := by
    rw [hlam]
    linear_combination hs - s * h3
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hl
    exact one_ne_zero (show (1 : AlgebraicClosure (ZMod 3)) = 0 by linear_combination -hl)
  have hlam1 : lam ≠ 1 := by
    intro h1
    rw [h1] at hl
    exact one_ne_zero (show (1 : AlgebraicClosure (ZMod 3)) = 0 by linear_combination hl)
  obtain ⟨y, hy⟩ : ∃ y : AlgebraicClosure (ZMod 3), y ^ 2 = lam :=
    IsAlgClosed.exists_pow_nat_eq lam (by norm_num)
  have hns := OMA.P_mo_484620.nonsing h3 lam y hl hy
  obtain ⟨P, hP⟩ : ∃ P : (OMA.S_mo_484620.legendre lam).toAffine.Point,
      P = WeierstrassCurve.Affine.Point.some (-lam) y hns := ⟨_, rfl⟩
  have hP2 : P + P = -P := by
    rw [hP]
    exact OMA.P_mo_484620.double_eq_neg h3 lam y hl hy hns
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hP3 : 3 • P = 0 := by
    rw [three_nsmul, hP2]
    simp
  have hord : addOrderOf P = 3 := addOrderOf_eq_prime hP3 hP0
  have hord' : OMA.S_mo_484620.IsOrdinary 3 (OMA.S_mo_484620.legendre lam) := by
    unfold OMA.S_mo_484620.IsOrdinary
    exact ⟨P, hP0, hP3⟩
  have hx : P.xRep = ![-(lam ^ 1), 1] := by
    rw [hP]
    simp
  have := h 3 (by norm_num) lam hlam0 hlam1 hord' 1 P (Or.inr hx)
  rw [hord] at this
  exact absurd this (by norm_num)
