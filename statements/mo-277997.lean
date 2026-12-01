import Mathlib

/-! # How to count isomorphism types of arbitrary structures?
https://mathoverflow.net/questions/277997
-/
namespace OMA.S_mo_277997

/-- Atomic relation slots on a labeled carrier of size n. -/
abbrev Slots {σ : Type} (k : σ → ℕ) (n : ℕ) := Σ r : σ, Fin (k r) → Fin n

abbrev Structures {σ : Type} (k : σ → ℕ) (n : ℕ) := Slots k n → Bool

def permute {σ : Type} {k : σ → ℕ} {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Slots k n) : Slots k n := ⟨x.1, fun i => p (x.2 i)⟩

instance relabel {σ : Type} (k : σ → ℕ) (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Structures k n) where
  smul p A x := A (permute p⁻¹ x)
  one_smul A := rfl
  mul_smul p q A := rfl

abbrev Types {σ : Type} (k : σ → ℕ) (n : ℕ) := Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures k n))

/-- Cycles of the induced permutation on all tagged tuples. -/
abbrev Cycles {σ : Type} (k : σ → ℕ) {n : ℕ} (p : Equiv.Perm (Fin n)) := Quot (fun x y : Slots k n => permute p x = y)

theorem main : ∀ {σ : Type} (k : σ → ℕ) (_ : ∀ r, 0 < k r) (n : ℕ),
    (Finite (Slots k n) → Nat.card (Types k n) = (∑ p : Equiv.Perm (Fin n), 2 ^ Nat.card (Cycles k p)) / n.factorial) ∧
    (Infinite (Slots k n) → Cardinal.mk (Types k n) = 2 ^ Cardinal.mk (Slots k n)) := by sorry

end OMA.S_mo_277997
