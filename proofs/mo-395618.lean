import OMAStatements.S_mo_395618
import Mathlib

/-!
MathOverflow 395618. An odd polynomial vanishes at `0`, so its error on `[0, 1]` is at least
`|1 - 0| = 1`; the zero polynomial has error exactly `1`. For `p = c X ^ d` the error is at least
`|1 - c|` (the value at `1`) and, when `0 ≤ c ≤ 2`, at most `1`. Hence `c X ^ d` is a best odd
approximation exactly when `0 ≤ c ≤ 2`. For `X ^ d` the error is at least `1`, and
`|1 - x ^ d| = 1 - x ^ d ≥ 1` on `[0, 1]` forces `x = 0`.
-/

namespace OMA.MO395618

open OMA.S_mo_395618 Polynomial

lemma bdd (p : Polynomial ℝ) :
    BddAbove ((fun x : ℝ => |1 - p.eval x|) '' Set.Icc (0 : ℝ) 1) := by
  apply IsCompact.bddAbove_image isCompact_Icc
  exact (continuous_abs.comp (continuous_const.sub p.continuous)).continuousOn

lemma le_error (p : Polynomial ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |1 - p.eval x| ≤ error p :=
  le_csSup (bdd p) ⟨x, hx, rfl⟩

lemma error_le (p : Polynomial ℝ) (M : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |1 - p.eval x| ≤ M) : error p ≤ M := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩⟩
  · rintro y ⟨x, hx, rfl⟩
    exact h x hx

lemma one_le_error_of_odd (q : Polynomial ℝ) (hq : OddPolynomial q) : 1 ≤ error q := by
  have h0 : q.eval 0 = 0 := by
    have := hq 0
    rw [neg_zero] at this
    linarith
  have := le_error q 0 ⟨le_refl 0, zero_le_one⟩
  rw [h0] at this
  simpa using this

end OMA.MO395618

open OMA.S_mo_395618 OMA.MO395618 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_395618.main := by
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact absurd hd (by decide)
  have hodd : ∀ c : ℝ, OddPolynomial (C c * X ^ d) := by
    intro c x
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [hd.neg_pow]
    ring
  constructor
  · intro c
    constructor
    · rintro ⟨_, _, hmin⟩
      have h0 : error (0 : Polynomial ℝ) ≤ 1 := by
        apply error_le
        intro x _
        simp
      have hz : OddPolynomial (0 : Polynomial ℝ) := by
        intro x
        simp
      have h1 := hmin 0 (by simp) hz
      have h2 := le_error (C c * X ^ d) 1 ⟨zero_le_one, le_refl 1⟩
      simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h2
      have h3 : |1 - c| ≤ 1 := by linarith
      rw [abs_le] at h3
      constructor <;> linarith [h3.1, h3.2]
    · rintro ⟨hc0, hc2⟩
      refine ⟨natDegree_C_mul_X_pow_le c d, hodd c, ?_⟩
      intro q _ hq
      have h1 := one_le_error_of_odd q hq
      have h2 : error (C c * X ^ d) ≤ 1 := by
        apply error_le
        intro x hx
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        have hx0 : 0 ≤ x ^ d := pow_nonneg hx.1 d
        have hx1 : x ^ d ≤ 1 := pow_le_one₀ hx.1 hx.2
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hc0 hx0, mul_nonneg hc0 (sub_nonneg.mpr hx1)]
      linarith
  · intro x hx hxe
    have hX : (X : Polynomial ℝ) ^ d = C 1 * X ^ d := by simp
    have h1 : 1 ≤ error ((X : Polynomial ℝ) ^ d) := by
      rw [hX]
      exact one_le_error_of_odd _ (hodd 1)
    rw [← hxe] at h1
    simp only [eval_pow, eval_X] at h1
    have hx0 : 0 ≤ x ^ d := pow_nonneg hx.1 d
    have hx1 : x ^ d ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h6 : |1 - x ^ d| = 1 - x ^ d := abs_of_nonneg (by linarith)
    rw [h6] at h1
    have h7 : x ^ d = 0 := by linarith
    exact (pow_eq_zero_iff hd0).mp h7
