import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differential operators and rules Ore polynomial

Source: https://mathoverflow.net/questions/300428

The statement distinguishes the time derivative of a trajectory from composition with its
multiplication operator. The Ore rule is a pointwise product rule on differentiable test
functions and coefficients, so it applies to meromorphic coefficients at regular times.
It also gives the variation of the residuals of both the explicit and the implicit equations,
at a fixed time. In the implicit case the position and velocity coefficients are the two
partial Fréchet derivatives at the reference position and velocity. Commuting differentiation
past the velocity coefficient adds its time derivative applied to the variation.
A scalar example shows that the two orders can give different homogeneous equations and
that the linearized operator applied to the reference trajectory can be nonzero even
when that trajectory solves the nonlinear equation.
-/

namespace OMA.S_mo_300428

section Operators

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Time differentiation, with values in the trajectory space. -/
noncomputable def D (x : 𝕜 → E) : 𝕜 → E := deriv x

/-- A vector curve acting by multiplication on a scalar test function. -/
def scalarMulOp (x : 𝕜 → E) (g : 𝕜 → 𝕜) : 𝕜 → E := fun t => g t • x t

/-- A matrix curve acting by pointwise multiplication on a vector curve. -/
def mulOp (B : 𝕜 → E →L[𝕜] G) (x : 𝕜 → E) : 𝕜 → G := fun t => B t (x t)

/-- The perturbed trajectory with parameter `ε`. -/
def perturb (r x : 𝕜 → E) (ε : 𝕜) : 𝕜 → E := fun t => r t + ε • x t

/-- Position and velocity at time `t`. -/
noncomputable def stateVelocity (r : 𝕜 → E) (t : 𝕜) : E × E := (r t, D r t)

/-- The position partial derivative of the implicit residual along a reference trajectory. -/
noncomputable def positionCoeff (F : E × E → G) (r : 𝕜 → E) (t : 𝕜) : E →L[𝕜] G :=
  (fderiv 𝕜 F (stateVelocity r t)).comp (ContinuousLinearMap.inl 𝕜 E E)

/-- The velocity partial derivative of the implicit residual along a reference trajectory. -/
noncomputable def velocityCoeff (F : E × E → G) (r : 𝕜 → E) (t : 𝕜) : E →L[𝕜] G :=
  (fderiv 𝕜 F (stateVelocity r t)).comp (ContinuousLinearMap.inr 𝕜 E E)

/-- The implicit operator with the velocity coefficient to the left of differentiation. -/
noncomputable def leftOrdered (A B : 𝕜 → E →L[𝕜] G) (x : 𝕜 → E) : 𝕜 → G :=
  mulOp B (D x) + mulOp A x

/-- The implicit operator with differentiation to the left of the velocity coefficient. -/
noncomputable def rightOrdered (A B : 𝕜 → E →L[𝕜] G) (x : 𝕜 → E) : 𝕜 → G :=
  D (mulOp B x) + mulOp A x

end Operators

abbrev State (𝕜 : Type*) (n : ℕ) := Fin n → 𝕜

theorem main :
    (∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] (n : ℕ)
        (x : 𝕜 → State 𝕜 n) (t : 𝕜) (v : State 𝕜 n), HasDerivAt x v t →
      D x t = v ∧
      (∀ g : 𝕜 → 𝕜, DifferentiableAt 𝕜 g t →
        D (scalarMulOp x g) t = scalarMulOp (D x) g t + scalarMulOp x (D g) t ∧
        D (scalarMulOp x g) t - scalarMulOp x (D g) t = scalarMulOp (D x) g t) ∧
      D (scalarMulOp x (fun _ => 1)) t = v ∧
      scalarMulOp x (D (fun _ => 1)) t = 0 ∧
      D (scalarMulOp x (fun s => 1 + (s - t))) t = v + x t) ∧
    (∀ (n : ℕ) (f : State ℝ n → State ℝ n) (r x : ℝ → State ℝ n) (t : ℝ),
      DifferentiableAt ℝ r t → DifferentiableAt ℝ x t → DifferentiableAt ℝ f (r t) →
      HasDerivAt (fun ε => D (perturb r x ε) t - f (perturb r x ε t))
        (D x t - mulOp (fun s => fderiv ℝ f (r s)) x t) 0 ∧
      (D x t - mulOp (fun s => fderiv ℝ f (r s)) x t = 0 ↔
        D x t = fderiv ℝ f (r t) (x t))) ∧
    (∀ (n m : ℕ) (F : State ℝ n × State ℝ n → State ℝ m)
        (r x : ℝ → State ℝ n) (t : ℝ),
      DifferentiableAt ℝ r t → DifferentiableAt ℝ x t →
      DifferentiableAt ℝ F (stateVelocity r t) →
      HasDerivAt (fun ε => F (stateVelocity (perturb r x ε) t))
        (leftOrdered (positionCoeff F r) (velocityCoeff F r) x t) 0) ∧
    (∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] (n m : ℕ)
        (A B : 𝕜 → State 𝕜 n →L[𝕜] State 𝕜 m) (t : 𝕜),
      DifferentiableAt 𝕜 B t →
      (∀ x : 𝕜 → State 𝕜 n, DifferentiableAt 𝕜 x t →
        D (mulOp B x) t = mulOp (D B) x t + mulOp B (D x) t ∧
        rightOrdered A B x t = leftOrdered A B x t + mulOp (D B) x t) ∧
      ((∀ x : 𝕜 → State 𝕜 n, DifferentiableAt 𝕜 x t →
        rightOrdered A B x t = leftOrdered A B x t) ↔ D B t = 0)) ∧
    (let F : ℝ × ℝ → ℝ := fun p => p.1 * (p.2 - 1)
     let r : ℝ → ℝ := fun t => t + 1
     let x : ℝ → ℝ := fun _ => 1
     (∀ t, F (stateVelocity r t) = 0) ∧
     (∀ p, DifferentiableAt ℝ F p) ∧
     (∀ t, leftOrdered (positionCoeff F r) (velocityCoeff F r) x t = 0) ∧
     rightOrdered (positionCoeff F r) (velocityCoeff F r) x 0 = 1 ∧
     leftOrdered (positionCoeff F r) (velocityCoeff F r) r 0 = 1 ∧
     rightOrdered (positionCoeff F r) (velocityCoeff F r) r 0 = 2) := by sorry

end OMA.S_mo_300428
