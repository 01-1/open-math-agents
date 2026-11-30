import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

/-!
# Finite vanishing order of a modular elliptic L-function at s = 1

Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H1`: if a weight-2 cusp form
`f` for `Γ₀(N)` has Fourier coefficients matching `E.LFunction`, then `ModularForm.L _ f`
is entire and not identically zero (its Dirichlet series converges absolutely in a right
half-plane by Hecke's bound and has first coefficient `E.LFunction 1 = 1 ≠ 0`), so its
analytic order at `1` is finite.
-/

open Filter

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E _ N _ f hc
  let M : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ M := CuspForm.differentiable_L _ f
  have hne : M ≠ 0 := by
    intro h0
    let c : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    have h1 : E.LFunction 1 = 1 := by
      have hmul : E.LFunction.IsMultiplicative := by
        unfold WeierstrassCurve.LFunction
        refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦ ?_
        unfold WeierstrassCurve.localEulerFactor
        by_cases hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
        · have : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            Fintype.ofFinite _
          refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
            (by simp [WeierstrassCurve.localPowerSeries])
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.isPrimePow_card _
        · have : Infinite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            not_finite_iff_infinite.mp hfin
          rw [Nat.card_eq_zero_of_infinite]
          have hfun : ArithmeticFunction.ofPowerSeries 0
              ((E.baseChange (p.adicCompletion ℚ)).localPowerSeries
                (p.adicCompletionIntegers ℚ)) = 1 := by
            ext n
            simp [ArithmeticFunction.ofPowerSeries, WeierstrassCurve.localPowerSeries]
          rw [hfun]
          exact ArithmeticFunction.isMultiplicative_one
      exact hmul.map_one
    have habs : LSeries.abscissaOfAbsConv c < ⊤ := by
      have hw : ((CongruenceSubgroup.Gamma0 N).map
          (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 :=
        CongruenceSubgroup.strictWidthInfty_Gamma0 N
      have hO := CuspFormClass.qExpansion_isBigO f
      rw [hw] at hO
      have hc_eq : LSeries.abscissaOfAbsConv c =
          LSeries.abscissaOfAbsConv (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) :=
        LSeries.abscissaOfAbsConv_congr fun {n} hn ↦ (hc n (Nat.pos_of_ne_zero hn)).symm
      rw [hc_eq]
      exact (LSeries.abscissaOfAbsConv_le_of_isBigO_rpow hO).trans_lt
        (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top 1))
    have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have heq := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
        (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f c hc (s := (x : ℂ)) (by simpa using hx)
      exact heq.symm.trans (congrFun h0 (x : ℂ))
    have hc1 := (LSeries_eventually_eq_zero_iff'.mp hev).resolve_right habs.ne 1 one_ne_zero
    simp [c, h1] at hc1
  have htop : analyticOrderAt M 1 ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) fun z ↦ hdiff.analyticAt z).mp hne
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp htop
  exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hdiff.analyticAt 1)).mp ha.symm⟩
