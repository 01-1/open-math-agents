import Mathlib

/-!
# Can the corollary of the Ihara–Bass formula be extended to $u^2 = 1$?

Source: https://mathoverflow.net/questions/335769

For a finite undirected simple graph $G = (V, E)$ with adjacency matrix $A$, diagonal degree
matrix $D$, and non-backtracking matrix $B$ indexed by directed edges (darts) with
$$B(a \to b, c \to d) = \delta_{bc}(1 - \delta_{ad}),$$
the Ihara–Bass formula implies that for $\lambda \neq \pm 1$, every root of $\det(B - \lambda I)$
is a root of $\det(\lambda^2 I - \lambda A + (D - I))$.

The question asks whether this corollary can be extended to $\lambda^2 = 1$ (equivalently
$u^2 = 1$). We formalize this extension as `main` (and disprove it in `OMA.disproof`).
-/

namespace OMA.S_mo_335769

/-- The non-backtracking matrix $B$ of a finite simple graph $G$, indexed by its directed edges
(`G.Dart`), defined by $B(a \to b, c \to d) = \delta_{bc}(1 - \delta_{ad})$. -/
def nonBacktrackingMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Matrix G.Dart G.Dart ℝ :=
  Matrix.of fun e₁ e₂ => if e₁.snd = e₂.fst ∧ e₁.fst ≠ e₂.snd then 1 else 0

/-- The diagonal degree matrix $D$ of a finite simple graph $G$. -/
noncomputable def degreeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun v => (G.degree v : ℝ)

/-- Extension of the Ihara–Bass corollary to $\lambda^2 = 1$: for every nonempty finite simple
graph $G$ and every $\lambda \in \mathbb{R}$ with $\lambda^2 = 1$, if $\det(B - \lambda I) = 0$,
then $\det(\lambda^2 I - \lambda A + (D - I)) = 0$. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ),
      lam ^ 2 = 1 →
      (nonBacktrackingMatrix G - lam • (1 : Matrix G.Dart G.Dart ℝ)).det = 0 →
      (lam ^ 2 • (1 : Matrix V V ℝ) - lam • G.adjMatrix ℝ + (degreeMatrix G - 1)).det = 0 := by
  sorry

end OMA.S_mo_335769
