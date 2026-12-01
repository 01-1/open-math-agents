import Mathlib

/-! # Affine space structure on the space of Hermitian connections
Source: https://mathoverflow.net/questions/185670

Work over a commutative real algebra (in geometry, the smooth functions,
with the module of vector fields). The output index is lowered by the metric
and placed last. The affine model is obtained by projecting the torsion
*difference*, not by treating the potential difference as a two-form.
-/
namespace OMA.S_mo_185670

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module R V]

abbrev Form (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  V →ₗ[R] V →ₗ[R] V →ₗ[R] R

def HermitianDifference (J : V →ₗ[R] V) (A : Form R V) : Prop :=
  (∀ x y z, A x y z = - A x z y) ∧
  (∀ x y z, A x (J y) (J z) = A x y z)

def Torsion11 (J : V →ₗ[R] V) (B : Form R V) : Prop :=
  (∀ x y z, B x y z = - B y x z) ∧
  (∀ x y z, B (J x) (J y) z = B x y z)

def Projects (J : V →ₗ[R] V) (A B : Form R V) : Prop :=
  ∀ x y z, B x y z = algebraMap ℝ R (1/2) *
    (A x y z - A y x z + A (J x) (J y) z - A (J y) (J x) z)

theorem main :
    (∀ (R V : Type*) [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module R V]
      (J : V →ₗ[R] V), (∀ x, J (J x) = -x) →
      (∀ A : Form R V, HermitianDifference J A → ∃! B, Torsion11 J B ∧ Projects J A B) ∧
      (∀ B : Form R V, Torsion11 J B → ∃! A, HermitianDifference J A ∧ Projects J A B)) ∧
    (∃ (J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (A : Form ℝ (ℝ × ℝ)),
      (∀ x, J (J x) = -x) ∧ HermitianDifference J A ∧
      ∃ x y z, A (J x) (J y) z ≠ A x y z) := by sorry

end OMA.S_mo_185670
