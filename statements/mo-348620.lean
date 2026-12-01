import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Expressing the inverse Dixon function in terms of more familiar functions

Source: https://mathoverflow.net/questions/348620

The inverse starts at the Dixon point `(0, 1)` on the complex cubic. A path
on the regular affine locus specifies the branch and has arbitrary endpoint
`(z, y(1))`. Right derivatives allow piecewise smooth paths. The Dixon
differential is `dx / (y² - a*x)`, expressed in the complementary chart
as `dy / (a*y - x²)` at ramification points of the x-projection.

For `a³ + 1 ≠ 0` the formula uses the standard Weierstrass elliptic
integral of the first kind with the invariants in the question. Its
branch is specified by the image path under the explicit rational
substitution `(weierstrassX, weierstrassY)`. For `a³ + 1 = 0` the
formula uses an elementary logarithm, normalized to zero and continued
along an explicit cross ratio.
-/

namespace OMA.S_mo_348620

open Set MeasureTheory

noncomputable section

def cubic (a x y : ℂ) : ℂ := x ^ 3 + y ^ 3 - 3 * a * x * y - 1

def xDenom (a x y : ℂ) : ℂ := y ^ 2 - a * x

def yNumer (a x y : ℂ) : ℂ := a * y - x ^ 2

def speed (f : ℝ → ℂ) (t : ℝ) : ℂ := derivWithin f (Ioi t) t

def dixonIntegrand (a : ℂ) (x y : ℝ → ℂ) (t : ℝ) : ℂ :=
  if xDenom a (x t) (y t) ≠ 0 then speed x t / xDenom a (x t) (y t)
  else speed y t / yNumer a (x t) (y t)

def g₂ (a : ℂ) : ℂ := a * (a ^ 3 - 8) / 12

def g₃ (a : ℂ) : ℂ := (8 - 20 * a ^ 3 - a ^ 6) / 216

def weierstrassX (a x y : ℂ) : ℂ :=
  (1 + a ^ 3) / (3 * (x + y + a)) - a ^ 2 / 4

def weierstrassY (a x y : ℂ) : ℂ :=
  (1 + a ^ 3) * (x - y) / (3 * (x + y + a))

/-- The Weierstrass elliptic integral of the first kind on
`v² = 4u³ - G₂*u - G₃`. It integrates `du / v` along the lifted path.
At a branch point it uses the regular chart `2 dv / (12u² - G₂)`. -/
def weierstrassIntegral (G₂ : ℂ) (u v : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, if v t ≠ 0 then speed u t / v t
    else 2 * speed v t / (12 * u t ^ 2 - G₂)

def rootPlus : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

def rootMinus : ℂ := (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2

def crossRatio (a x : ℂ) : ℂ :=
  ((a * x - rootPlus) / (a * x - rootMinus)) * (rootMinus / rootPlus)

theorem main :
    ∀ (a : ℂ) (x y : ℝ → ℂ),
      x 0 = 0 → y 0 = 1 →
      ContinuousOn x (Icc 0 1) → ContinuousOn y (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, cubic a (x t) (y t) = 0 ∧
        (xDenom a (x t) (y t) ≠ 0 ∨ yNumer a (x t) (y t) ≠ 0)) →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        DifferentiableWithinAt ℝ x (Ioi t) t ∧
        DifferentiableWithinAt ℝ y (Ioi t) t) →
      IntervalIntegrable (dixonIntegrand a x y) volume 0 1 →
      let D := ∫ t in (0 : ℝ)..1, dixonIntegrand a x y t
      (a ^ 3 + 1 ≠ 0 →
        let u := fun t => weierstrassX a (x t) (y t)
        let v := fun t => weierstrassY a (x t) (y t)
        g₂ a ^ 3 - 27 * g₃ a ^ 2 ≠ 0 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, v t ^ 2 = 4 * u t ^ 3 - g₂ a * u t - g₃ a) ∧
        D = weierstrassIntegral (g₂ a) u v) ∧
      (a ^ 3 + 1 = 0 →
        (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = 0 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = crossRatio a (x t)) ∧
        ∀ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) → L 0 = 0 →
          (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = crossRatio a (x t)) →
          D = L 1 / (a * (rootPlus - rootMinus))) := by sorry

end

end OMA.S_mo_348620
