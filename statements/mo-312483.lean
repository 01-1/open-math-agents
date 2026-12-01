import Mathlib

/-! # A sufficient condition for homogeneity of the dual of a rational polyhedral cone
Source: https://mathoverflow.net/questions/312483

The condition is smoothness: the cone is the positive hull of a lattice basis.
Matrix columns are the basis vectors, and the inverse matrix is integral. -/
namespace OMA.S_mo_312483
open Matrix
abbrev V (d : ℕ) (R : Type) := Fin d → R

def dual {d : ℕ} (C : Set (V d ℝ)) : Set (V d ℝ) :=
  {u | ∀ y ∈ C, 0 ≤ dotProduct u y}

def homogeneous {d : ℕ} (C : Set (V d ℝ)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → V d ℤ) (δ : V d ℤ),
    (∀ j, (fun k => (a j k : ℝ)) ∈ C) ∧
    (∀ j, dotProduct (a j) δ = 1) ∧
    ∀ z : V d ℤ, (fun k => (z k : ℝ)) ∈ C →
      ∃ c : Fin n → ℕ, ∀ k, z k = ∑ j, (c j : ℤ) * a j k

theorem main : ∀ (d : ℕ), 0 < d → ∀ (C : Set (V d ℝ))
    (A B : Matrix (Fin d) (Fin d) ℤ), A * B = 1 → B * A = 1 →
    C = {y | ∃ t : V d ℝ, (∀ i, 0 ≤ t i) ∧ y = (A.map (fun x => (x : ℝ))).mulVec t} →
    homogeneous (dual C) := by sorry
end OMA.S_mo_312483
