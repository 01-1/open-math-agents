import Mathlib
/-! # Sequential prize searching
https://mathoverflow.net/questions/334560

Finite-horizon subset dynamic program, returning a minimizing itinerary. The comparison-based algorithm works over any linearly ordered field, including the reals.
-/
namespace OMA.S_mo_334560
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : ℕ}
def V (p c : Fin N → K) : List (Fin N) → K
  | [] => 1
  | i :: t => c i + (1 - p i) * V p c t

def pick (f : List (Fin N) → K) : List (List (Fin N)) → List (Fin N)
  | [] => []
  | a :: l => let b := pick f l; if f a ≤ f b then a else b

def plan (p c : Fin N → K) : ℕ → Finset (Fin N) → List (Fin N)
  | 0, _ => []
  | k+1, s => pick (V p c) (((List.finRange N).filter (fun i => decide (i ∈ s))).map (fun i => i :: plan p c k (s.erase i)))

def valid (s : Finset (Fin N)) (k : ℕ) (t : List (Fin N)) : Prop := t.Nodup ∧ t.length ≤ k ∧ ∀ i ∈ t, i ∈ s

theorem main : ∀ (p c : Fin N → K), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ c i) → ∀ n : ℕ, let t := plan p c n Finset.univ; valid Finset.univ n t ∧ ∀ u, valid Finset.univ n u → V p c t ≤ V p c u := by sorry
end OMA.S_mo_334560
