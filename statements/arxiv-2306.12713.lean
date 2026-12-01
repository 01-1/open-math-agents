import Mathlib

/-!
# The Oberwolfach problem (Ringel's conjecture)

Source: https://arxiv.org/abs/2306.12713 · posed by G. Ringel (1967).

The Oberwolfach problem `OP(F)` for a `2`-regular graph `F` of order `v` asks whether the complete
graph `K_v` (`v` odd), respectively `K_v` minus a `1`-factor (`v` even), admits a decomposition into
copies of `F`.

Credit: @jazspid
-/

namespace OMA.S_arxiv_2306_12713

open SimpleGraph

/-- The Oberwolfach conjecture: a `2`-regular graph `F` on `v` vertices decomposes the edge set of
`K_v`, leaving over exactly a `1`-factor when `v` is even. -/
theorem main :
    ∀ (v : ℕ) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj],
      F.IsRegularOfDegree 2 → 3 ≤ v →
        ∃ (ι : Type) (_ : Fintype ι) (E : ι → Finset (Sym2 (Fin v)))
          (R : Finset (Sym2 (Fin v))),
          (∀ i, Nonempty (SimpleGraph.fromEdgeSet ((E i : Finset (Sym2 (Fin v))) :
            Set (Sym2 (Fin v))) ≃g F)) ∧
            (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
              (∀ i, Disjoint (E i) R) ∧
                (∀ e ∈ (⊤ : SimpleGraph (Fin v)).edgeSet, e ∈ R ∨ ∃ i, e ∈ E i) ∧
                  (∀ e ∈ R, e ∈ (⊤ : SimpleGraph (Fin v)).edgeSet) ∧
                    (Odd v → R = ∅) ∧
                      (Even v → ∀ x : Fin v, ∃! e ∈ R, x ∈ e) := by
  sorry

end OMA.S_arxiv_2306_12713
