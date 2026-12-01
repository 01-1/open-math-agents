import OMAStatements.S_mo_72978
import Mathlib

/-!
# MathOverflow 72978: jointly measurable Radon–Nikodym derivatives of translates

The translates `x ↦ P_x = (y ↦ x⁻¹ y)_* P` form a Markov kernel `κ : G → G` (measurability in `x`
follows from joint measurability of `(x, y) ↦ x⁻¹ y`). Since a Polish space has a countably
generated Borel σ-algebra, Mathlib's kernel Radon–Nikodym derivative `κ.rnDeriv (const P)` is
jointly measurable on `G × G` and, for every `x`, agrees `P`-a.e. with `dP_x/dP`
(`Kernel.rnDeriv_eq_rnDeriv_measure`). Taking real parts gives `Φ`. (The quasi-invariance
hypotheses are not needed for this.)
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_72978

theorem OMA.solution : type_of% @OMA.S_mo_72978.main := by
  intro G _ _ _ _ _ _ _ P _ _ _
  have hmul : ∀ x : G, Measurable fun y : G => x⁻¹ * y := fun x => measurable_const_mul x⁻¹
  have hjoint : Measurable fun p : G × G => p.1⁻¹ * p.2 := measurable_fst.inv.mul measurable_snd
  let κ : Kernel G G :=
    { toFun := fun x => leftTranslate G P x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        have : (fun x : G => leftTranslate G P x s) =
            fun x => P (Prod.mk x ⁻¹' {p : G × G | p.1⁻¹ * p.2 ∈ s}) := by
          funext x
          rw [leftTranslate, Measure.map_apply (hmul x) hs]
          rfl
        rw [this]
        exact measurable_measure_prodMk_left (hjoint hs) }
  have hκ : ∀ x, κ x = leftTranslate G P x := fun x => rfl
  haveI : IsMarkovKernel κ := ⟨fun x => by
    rw [hκ, leftTranslate]
    exact Measure.isProbabilityMeasure_map (hmul x).aemeasurable⟩
  let η : Kernel G G := Kernel.const G P
  refine ⟨fun p => (κ.rnDeriv η p.1 p.2).toReal, fun p => ENNReal.toReal_nonneg,
    (Kernel.measurable_rnDeriv κ η).ennreal_toReal, fun x => ?_⟩
  have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)
  rw [Kernel.const_apply, hκ] at h
  filter_upwards [h] with y hy
  simp only [hy]
