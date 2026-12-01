import Mathlib

open scoped BigOperators Matrix

namespace OMA.S_mo_476959

def lagWindows (s : ℕ → ℝ) (k n : ℕ) : Matrix (Fin k) (Fin n) ℝ :=
  fun i j => s (i.val+j.val)

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

abbrev Sample (d : ℕ) := Bool × (Fin d → Bool)

def signValue {d : ℕ} (p : Sample d) (i : Fin d) : ℝ :=
  if p.2 i then 1 else -1

noncomputable def amplitude (b : Bool) : ℝ :=
  if b then Real.sqrt 2 else 0

noncomputable def scaledSign {d : ℕ} (p : Sample d) (i : Fin d) : ℝ :=
  amplitude p.1 * signValue p i

theorem main :
    (∀ (k n : ℕ) (s : ℕ → ℝ) (v : Fin k → ℝ),
      let X := lagWindows s k n;
      let C := X * Xᵀ;
      v ⬝ᵥ (C *ᵥ v) = ∑ j : Fin n, (∑ i : Fin k, v i * s (i.val+j.val))^2 ∧
        (C *ᵥ v = 0 ↔ ∀ j : Fin n, (∑ i : Fin k, v i * s (i.val+j.val)) = 0)) ∧
    (∃ x y : ℕ → ℝ,
      lagWindows x 2 5 * (lagWindows x 2 5)ᵀ = lagWindows y 2 5 * (lagWindows y 2 5)ᵀ ∧
      (∑ t : Fin 4, x t.val * x (t.val+2)) ≠ ∑ t : Fin 4, y t.val * y (t.val+2)) ∧
    (∀ (d : ℕ) (i j : Fin d),
      average (fun p : Sample d => signValue p i) = 0 ∧
      average (fun p : Sample d => scaledSign p i) = 0 ∧
      average (fun p : Sample d => signValue p i * signValue p j) = (if i=j then 1 else 0) ∧
      average (fun p : Sample d => scaledSign p i * scaledSign p j) = (if i=j then 1 else 0) ∧
      average (fun p : Sample d => (signValue p i)^2 * (signValue p j)^2) = 1 ∧
      average (fun p : Sample d => (scaledSign p i)^2 * (scaledSign p j)^2) = 2) := by
  sorry

end OMA.S_mo_476959
