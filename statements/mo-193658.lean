import Mathlib

/-! # The Bilu–Linial conjecture and Ramanujan graphs
https://mathoverflow.net/questions/193658

`flip i j` indicates a crossed edge. The three operators below sum the
values at the neighbors, respectively in the base, with edge signs, and
in the actual two sheets of the cover. -/
namespace OMA.S_mo_193658
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def base (x : V → ℝ) (i : V) := ∑ j ∈ G.neighborFinset i, x j

def signed (flip : V → V → Bool) (x : V → ℝ) (i : V) :=
  ∑ j ∈ G.neighborFinset i, if flip i j then -x j else x j

def liftAdj (flip : V → V → Bool) (x : V × Bool → ℝ) (ib : V × Bool) :=
  ∑ j ∈ G.neighborFinset ib.1, x (j, if flip ib.1 j then !ib.2 else ib.2)

def Eig {X : Type} (A : (X → ℝ) → X → ℝ) (t : ℝ) :=
  ∃ x : X → ℝ, x ≠ 0 ∧ ∀ i, A x i = t * x i

noncomputable def bound (d : ℕ) : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)

def Ram {X : Type} (d : ℕ) (A : (X → ℝ) → X → ℝ) :=
  ∀ t, Eig A t → t = (d : ℝ) ∨ t = -(d : ℝ) ∨ (-bound d ≤ t ∧ t ≤ bound d)

theorem main : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 3 ≤ d → G.Connected → G.IsRegularOfDegree d →
    ∀ f : V → V → Bool, (∀ i j, f i j = f j i) →
    (∀ t, Eig (liftAdj G f) t ↔ Eig (base G) t ∨ Eig (signed G f) t) ∧
    ((∀ t, Eig (signed G f) t → -bound d ≤ t ∧ t ≤ bound d) →
      (Ram d (liftAdj G f) ↔ Ram d (base G))) := by sorry
end OMA.S_mo_193658
