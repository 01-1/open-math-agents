import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

/-!
# The Hecke L-function attached to an elliptic curve over the rationals has a finite order at 1

Step `H1` of the reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4`: if a weight two cusp form of level `N` has the
`q`-expansion coefficients of an elliptic curve over the rationals, then its Hecke L-function
has a finite order of vanishing at `1`: some derivative at `1` is nonzero and all the earlier
ones vanish.

The argument:

1. The L-function of a Weierstrass curve over a number field is a multiplicative arithmetic
   function (`ArithmeticFunction.isMultiplicative_eulerProduct`), so its first coefficient is `1`.
   No finiteness of residue fields is needed: a residue field is finite of prime power order, or
   infinite, and then the local factor is `1` by its junk value.
2. The Dirichlet series of the curve converges absolutely on `Re s > 2`, because it is the Hecke
   series of the cusp form (`CuspForm.hasSum_L`). No Hasse bound is needed.
3. A Dirichlet series with first coefficient `1` and a finite abscissa of absolute convergence is
   not eventually zero on the real axis (`LSeries_eventually_eq_zero_iff'`), and there it is the
   Hecke L-function of the cusp form (`hecke_eq_dirichlet_of_two_lt` of the reduction
   `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1`).
4. The Hecke L-function of a cusp form is entire (`CuspForm.differentiable_L`), and an entire
   function that is not the zero function has a finite order at every point.
-/

namespace OMANonvanishing

/-- The local power series of a Weierstrass curve has constant coefficient `1`. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local Euler factor of a Weierstrass curve is a multiplicative arithmetic function,
whether or not the residue field is finite. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _

/-- The first coefficient of the L-function of a Weierstrass curve is `1`. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 :=
  (isMultiplicative_LFunction W).map_one

/-- For a group of width one at `∞`, a sequence that agrees with the `q`-expansion coefficients of
a weight-two cusp form for `n ≥ 1` has an absolutely convergent Dirichlet series on `Re s > 2`. -/
theorem lseriesSummable_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) : LSeriesSummable c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  show Summable (LSeries.term c s)
  rw [he]
  exact h.summable

/-- The Hecke L-function of a weight-two cusp form with the coefficients of an elliptic curve is
not identically zero. -/
theorem exists_L_ne_zero (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ x : ℂ, ModularForm.L (two_pos : (0 : ℤ) < 2) f x ≠ 0 := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 :=
    lseriesSummable_of_two_lt (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc (by norm_num)
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) ≠ ⊤ := by
    intro htop
    have hle := hsum.abscissaOfAbsConv_le
    rw [htop] at hle
    exact absurd hle (by simp)
  have hne : ¬ ((fun x : ℝ ↦ LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) x) =ᶠ[Filter.atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · have := h0 1 one_ne_zero
      simp [LFunction_one] at this
    · exact habs htop
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop,
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (Filter.eventually_gt_atTop (2 : ℝ))).exists
  refine ⟨(x : ℂ), ?_⟩
  rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
    (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc (by simpa using hx)]
  exact hx0

end OMANonvanishing

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E _ N _ f hc
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have han : AnalyticAt ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 := hdiff.analyticAt 1
  have hfin : analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := OMANonvanishing.exists_L_ne_zero E N f hc
    exact hx (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 1)
      (analyticOrderAt_eq_top.mp htop) (Set.mem_univ x))
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfin
  exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp ha.symm⟩
