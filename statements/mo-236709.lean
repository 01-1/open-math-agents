import Mathlib

/-! # Conditions for continuity of non-simple eigenvectors
Source: https://mathoverflow.net/questions/236709

A continuous eigenspace projection gives local continuous normalized choices
through any prescribed normalized eigenvector. This does not force continuity
of a choice merely satisfying a uniform bound, even for a repeated largest
eigenvalue and constant projection. Finite real function spaces use the sup norm.
-/
namespace OMA.S_mo_236709
open scoped Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The projection takes values in the eigenspace and fixes it pointwise. -/
def Projects {n : ℕ} (A R : Mat n) (a : ℝ) : Prop :=
  (∀ v : Vec n, A *ᵥ (R *ᵥ v) = a • (R *ᵥ v)) ∧
  (∀ v : Vec n, A *ᵥ v = a • v → R *ᵥ v = v)

/-- The first two diagonal entries equal t, the remaining one is t-1. -/
noncomputable def family (t : ℝ) : Mat 3 := Matrix.diagonal (fun i => if i = 2 then t-1 else t)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (n : ℕ) (A R : X → Mat n) (a : X → ℝ),
      Continuous A → Continuous R → (∀ x, Projects (A x) (R x) (a x)) →
      ∀ (x : X) (w : Vec n) (c : ℝ), 0 < c → ‖w‖ = c → A x *ᵥ w = a x • w →
      ∃ (U : Set X) (v : X → Vec n), IsOpen U ∧ x ∈ U ∧ ContinuousOn v U ∧ v x = w ∧
        ∀ y ∈ U, ‖v y‖ = c ∧ A y *ᵥ v y = a y • v y) ∧
    (Continuous family ∧ ∃ (R : Mat 3) (v : ℝ → Vec 3),
      (∀ t, Projects (family t) R t ∧ family t *ᵥ v t = t • v t ∧ ‖v t‖ = 1) ∧
      (∀ s t, ‖v s - v t‖ < 1 + 1) ∧ ¬ ContinuousAt v 0) := by sorry

end OMA.S_mo_236709
