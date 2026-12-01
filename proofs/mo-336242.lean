import OMAStatements.S_mo_336242
import Mathlib

/-!
# MathOverflow 336242: identifiability of the mixture `(1 - α) P + α f_* P = N(0, I)` for `α ≠ 1/2`

Put `a = 1 - α`, `b = α` and `D(A) = P(A) - Q(A)`. Subtracting the two mixture equations gives
`a D(A) = -b D(f⁻¹ A)` for every measurable `A`. Let `s = sup_A |D(A)| ≤ 1`.
* If `a > b`: `|D(A)| = (b/a) |D(f⁻¹ A)| ≤ (b/a) s`.
* If `b > a`: since `f` is a measurable bijection of a standard Borel space, `f '' B` is measurable
  and `f⁻¹ (f '' B) = B`, so `|D(B)| = (a/b) |D(f '' B)| ≤ (a/b) s`.
Either way `s ≤ c s` with `c < 1`, hence `s = 0` and `P = Q` (a contraction argument).
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_336242.main := by
  intro d α hα hα2 f hf P Q hP hQ hPeq hQeq
  set a : ℝ := 1 - α with ha
  set b : ℝ := α with hb
  have ha0 : 0 ≤ a := by rw [ha]; linarith [hα.2]
  have hb0 : 0 ≤ b := hα.1
  -- the real-valued mixture identity
  have key : ∀ A, MeasurableSet A →
      a * P.real A + b * P.real (f ⁻¹' A) = a * Q.real A + b * Q.real (f ⁻¹' A) := by
    intro A hA
    have h1 := congrArg (fun μ : Measure (Fin d → ℝ) => μ A) hPeq
    have h2 := congrArg (fun μ : Measure (Fin d → ℝ) => μ A) hQeq
    simp only [Measure.add_apply, Measure.smul_apply, Measure.map_apply hf hA, smul_eq_mul]
      at h1 h2
    have h := h1.trans h2.symm
    have hfin : ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (r : ℝ) (B : Set _),
        ENNReal.ofReal r * μ B ≠ ⊤ :=
      fun μ _ r B => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (hfin P _ _) (hfin P _ _), ENNReal.toReal_add (hfin Q _ _) (hfin Q _ _),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0] at h'
    simpa [measureReal_def] using h'
  set D : Set (Fin d → ℝ) → ℝ := fun A => P.real A - Q.real A with hD
  have hle1 : ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (A : Set _), μ.real A ≤ 1 :=
    fun μ _ A => ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans ENNReal.ofReal_one.symm.le)
  have hDb : ∀ A, |D A| ≤ 1 := by
    intro A
    have := hle1 P A; have := hle1 Q A
    have := measureReal_nonneg (μ := P) (s := A); have := measureReal_nonneg (μ := Q) (s := A)
    rw [abs_le]; constructor <;> simp only [hD] <;> linarith
  set S : Set ℝ := {x | ∃ A, MeasurableSet A ∧ x = |D A|} with hS
  have hbdd : BddAbove S := ⟨1, by rintro _ ⟨A, _, rfl⟩; exact hDb A⟩
  have hne : S.Nonempty := ⟨_, ∅, MeasurableSet.empty, rfl⟩
  set s := sSup S with hs
  have hmem : ∀ A, MeasurableSet A → |D A| ≤ s := fun A hA => le_csSup hbdd ⟨A, hA, rfl⟩
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) (hmem ∅ MeasurableSet.empty)
  have hc : ∃ c : ℝ, c < 1 ∧ 0 ≤ c ∧ ∀ A, MeasurableSet A → |D A| ≤ c * s := by
    rcases lt_or_gt_of_ne hα2 with hlt | hgt
    · have hab : b < a := by rw [ha, hb]; linarith
      have ha_pos : 0 < a := by linarith
      refine ⟨b / a, (div_lt_one ha_pos).mpr hab, div_nonneg hb0 ha_pos.le, fun A hA => ?_⟩
      have hrel : a * |D A| = b * |D (f ⁻¹' A)| := by
        have hk := key A hA
        have : a * D A = -(b * D (f ⁻¹' A)) := by simp only [hD]; linarith
        rw [← abs_of_nonneg ha0, ← abs_of_nonneg hb0, ← abs_mul, ← abs_mul, this, abs_neg]
      have hpre := hmem _ (hf hA)
      rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
      nlinarith [mul_le_mul_of_nonneg_left hpre hb0]
    · have hab : a < b := by rw [ha, hb]; linarith
      have hb_pos : 0 < b := by linarith
      refine ⟨a / b, (div_lt_one hb_pos).mpr hab, div_nonneg ha0 hb_pos.le, fun B hB => ?_⟩
      have himg : MeasurableSet (f '' B) :=
        MeasurableSet.image_of_measurable_injOn hB hf f.injective.injOn
      have hpre : f ⁻¹' (f '' B) = B := Set.preimage_image_eq B f.injective
      have hrel : b * |D B| = a * |D (f '' B)| := by
        have hk := key _ himg
        rw [hpre] at hk
        have : b * D B = -(a * D (f '' B)) := by simp only [hD]; linarith
        rw [← abs_of_nonneg ha0, ← abs_of_nonneg hb0, ← abs_mul, ← abs_mul, this, abs_neg]
      have himg' := hmem _ himg
      rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
      nlinarith [mul_le_mul_of_nonneg_left himg' ha0]
  obtain ⟨c, hc1, hc0, hcA⟩ := hc
  have hsc : s ≤ c * s := csSup_le hne (by rintro _ ⟨A, hA, rfl⟩; exact hcA A hA)
  have hs_zero : s ≤ 0 := by nlinarith
  ext A hA
  have hDA : D A = 0 := abs_nonpos_iff.mp ((hmem A hA).trans hs_zero)
  simp only [hD, sub_eq_zero, measureReal_def] at hDA
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P A) (measure_ne_top Q A)).mp hDA
