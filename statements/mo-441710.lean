import Mathlib

/-! # Question related to number of distinct forcing extensions of a countable model
https://mathoverflow.net/questions/441710
-/
namespace OMA.S_mo_441710

/-- The cylinder of a finite initial segment, specified by a length and any total representative. -/
def cyl (n : ℕ) (r : ℕ → ℕ) : Set (ℕ → ℕ) := {f | ∀ k < n, f k = r k}

def FinitelyMeetable (C : Set (ℕ → ℕ)) : Prop := ∀ n r, ∃ m ≥ n, ∃ s ∈ cyl n r, cyl m s ⊆ C

theorem main : ∀ C : ℕ → Set (ℕ → ℕ), (∀ i, FinitelyMeetable (C i)) →
    Cardinal.mk (↑(⋂ i, C i) : Type) = Cardinal.continuum := by sorry
end OMA.S_mo_441710
