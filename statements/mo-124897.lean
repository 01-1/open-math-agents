import Mathlib
/-! # Which graded subalgebras lift for a locally nilpotent derivation?
https://mathoverflow.net/questions/124897

A homogeneous component is encoded by its inverse image in the filtration piece (thus including the preceding piece). Test all polynomial expressions in representatives and their successive derivatives for unexpected initial forms, including expressions with leading-term cancellations. -/
namespace OMA.S_mo_124897
variable {A : Type*} [CommRing A] [Algebra ℂ A]
def F (D : Derivation ℂ A A) (n : ℕ) : Set A := {x | D^[n+1] x = 0}
def prev (D : Derivation ℂ A A) (n : ℕ) : Set A := {x | D^[n] x = 0}
def realizes (D : Derivation ℂ A A) (C : ℕ → Submodule ℂ A) (B : Subalgebra ℂ A) : Prop :=
 (∀ x ∈ B, D x ∈ B) ∧ ∀ n x, x ∈ C n ↔ ∃ b ∈ B, b ∈ F D n ∧ x-b ∈ prev D n
abbrev Ind (C : ℕ → Submodule ℂ A) := Σ n, C n
def valPoly {C : ℕ → Submodule ℂ A} (D : Derivation ℂ A A) (s : Ind C → A) := MvPolynomial.aeval (R := ℂ) (fun j : Ind C × ℕ => D^[j.2] (s j.1))
def good (D : Derivation ℂ A A) (C : ℕ → Submodule ℂ A) (s : Ind C → A) : Prop := (∀ i, s i ∈ F D i.1 ∧ (i.2:A) - s i ∈ prev D i.1) ∧ (∀ p n, valPoly D s p ∈ F D n → valPoly D s p ∈ C n)
theorem main : ∀ {A : Type*} [CommRing A] [Algebra ℂ A], [Algebra.FiniteType ℂ A] → [IsReduced A] → ∀ (D : Derivation ℂ A A), (∀ x : A, ∃ n : ℕ, D^[n] x = 0) → ∀ (C : ℕ → Submodule ℂ A), (∀ n, prev D n ⊆ C n) → (∀ n, (C n : Set A) ⊆ F D n) → (1:A) ∈ C 0 → (∀ i j x y, x ∈ C i → y ∈ C j → x*y ∈ C (i+j)) → (((∃ B, realizes D C B) ↔ ∃ s, good D C s) ∧ ∀ s, good D C s → realizes D C (valPoly D s).range) := by sorry
end OMA.S_mo_124897
