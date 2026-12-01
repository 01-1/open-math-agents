import Mathlib

/-! # Does the following variant of common belief exist?
Source: https://mathoverflow.net/questions/422806

Propositions are events (sets of possible worlds); belief maps take events to events.
-/
namespace OMA.S_mo_422806

def threshold {A W : Type*} [Fintype A] (s : ℝ) (B : A → Set W → Set W) (r : Set W) : Set W :=
  {w | ∃ S : Finset A, s * Fintype.card A < S.card ∧ ∀ a ∈ S, w ∈ B a r}

/-- Monotonicity of individual belief suffices, whereas without assumptions
on individual belief there need not be a fixed point, even for a tautological p. -/
theorem main : ∀ {A W : Type*} [Fintype A] [Nonempty A] [Nonempty W] (s : ℝ), 0 < s → s < 1 →
    (∀ (B : A → Set W → Set W), (∀ a, Monotone (B a)) → ∀ p : Set W,
      ∃ q : Set W, q = threshold s B (p ∩ q)) ∧
    (∃ B : A → Set W → Set W, ¬ ∃ q : Set W, q = threshold s B (Set.univ ∩ q)) := by sorry

end OMA.S_mo_422806
