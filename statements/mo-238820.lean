import Mathlib
/-! # On non-vanishing of Milnor K-groups for infinite fields
https://mathoverflow.net/questions/238820

Presentation by multilinear symbols and adjacent Steinberg relations.
-/
namespace OMA.S_mo_238820
abbrev Words (K : Type) [Field K] (n : ℕ) := FreeAbelianGroup (Fin n → Kˣ)
noncomputable def rel (K : Type) [Field K] (n : ℕ) : AddSubgroup (Words K n) := AddSubgroup.closure {r | (∃ (t : Fin n → Kˣ) (i : Fin n) (a b : Kˣ), r = FreeAbelianGroup.of (Function.update t i (a*b)) - FreeAbelianGroup.of (Function.update t i a) - FreeAbelianGroup.of (Function.update t i b)) ∨ (∃ (t : Fin n → Kˣ) (i j : Fin n), j.val = i.val + 1 ∧ (t i : K) + (t j : K) = 1 ∧ r = FreeAbelianGroup.of t)}
abbrev Milnor (K : Type) [Field K] (n : ℕ) := Words K n ⧸ rel K n
theorem main : ∀ (K : Type) [Field K] [Infinite K] (n : ℕ), 2 ≤ n → Nontrivial (Milnor K n) := by sorry
end OMA.S_mo_238820
