import Mathlib

/-! # Number of discrete Lipschitz functions with given Lipschitz constant
https://mathoverflow.net/questions/478459

Use the interval of possible values as codomain. On consecutive integer times,
the Lipschitz condition is equivalent to bounding each single step. The answer
is a finite transfer recurrence, initialized by the count of length-zero walks.
-/
namespace OMA.S_mo_478459

abbrev State (N : ℕ) := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))
def origin (N : ℕ) : State N := ⟨0, by simp⟩
abbrev Near {N : ℕ} (K : ℕ) (x y : State N) := |(x : ℤ) - (y : ℤ)| ≤ (K : ℤ)
abbrev Path (t K N : ℕ) (x : State N) :=
  {f : Fin (t+1) → State N // f 0 = x ∧ ∀ i : Fin t, Near K (f i.castSucc) (f i.succ)}

noncomputable def count (K N : ℕ) : ℕ → State N → ℕ
  | 0, _ => 1
  | t+1, x => ∑ y : {y : State N // Near K x y}, count K N t y.val

theorem main : ∀ (T K N : ℕ), 0 < T → 0 < K → 0 < N →
    Fintype.card (Path T K N (origin N)) = count K N T (origin N) := by sorry
end OMA.S_mo_478459
