import Mathlib

/-!
# Fifteen involutions whose ordered products form a matrix basis

Source: https://mathoverflow.net/questions/341854/matrices-whose-pairwise-products-form-a-basis

In size 11, the identity, fifteen involutions, and their 105 products taken
in increasing order of the two indices form a basis over the complex numbers.
-/

open Matrix

namespace OMA.S_mo_341854

def pairs : List (Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap fun i =>
    ((List.finRange 15).filter fun j => i < j).map fun j => (i, j)

def words {K : Type*} [Semiring K] (X : Fin 15 → Matrix (Fin 11) (Fin 11) K)
    (w : Fin 121) : Matrix (Fin 11) (Fin 11) K :=
  if w.val = 0 then 1
  else if h : w.val < 16 then X ⟨w.val - 1, by omega⟩
  else
    let p := pairs.getD (w.val - 16) (0, 0)
    X p.1 * X p.2

theorem main :
    ∃ X : Fin 15 → Matrix (Fin 11) (Fin 11) ℂ,
      (∀ i, X i ^ 2 = 1) ∧
      LinearIndependent ℂ (words X) ∧
      Submodule.span ℂ (Set.range (words X)) = ⊤ := by
  sorry

end OMA.S_mo_341854
