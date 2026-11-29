import OMAStatements.S_arxiv_2511_01719
import Mathlib

-- Disproof of arxiv-2511.01719 (Koch-Narayan, Conjecture 1: the bipartite bound m(n, gamma) on the
-- size of uniquely-dominatable bipartite graphs).
-- Credit: @SulkBash
--
-- Counterexample: the bipartite graph T on 13 vertices (sides {0..5} and {6..12}) with 22 edges
-- below. It has no isolated vertices, domination number 4 and the unique minimum dominating set
-- {1, 5, 6, 11}, but m(13, 4) = 21. The closed neighbourhoods N[8], N[12], N[6], N[11] are
-- pairwise disjoint, so every dominating set has at least 4 vertices, and a 4-element one picks
-- exactly one vertex from each; of the 36 such choices only {1, 5, 6, 11} dominates (decide).

namespace OMA.Disproof_arxiv_2511_01719

open OMA.S_arxiv_2511_01719
/-- The edges, between the sides `{0, …, 5}` and `{6, …, 12}`. -/
def E : List (Fin 13 × Fin 13) :=
  [(0, 6), (0, 7), (0, 9), (0, 10), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (2, 10), (2, 11),
    (3, 6), (3, 7), (3, 9), (3, 10), (4, 7), (4, 9), (4, 10), (4, 11), (5, 7), (5, 10), (5, 12)]

/-- The counterexample graph. -/
def T : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun a b => (a, b) ∈ E

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

/-- The four closed neighbourhoods `N[8]`, `N[12]`, `N[6]`, `N[11]`; they are pairwise disjoint. -/
def S1 : Finset (Fin 13) := {1, 8}
def S2 : Finset (Fin 13) := {5, 12}
def S3 : Finset (Fin 13) := {0, 3, 6}
def S4 : Finset (Fin 13) := {2, 4, 11}

/-- A dominating set meets the closed neighbourhood of every vertex. -/
theorem hit {D : Finset (Fin 13)} (hD : IsDominating T D) (v : Fin 13) (S : Finset (Fin 13))
    (hv : v ∈ S) (hS : ∀ u, T.Adj v u → u ∈ S) : ∃ x ∈ D, x ∈ S := by
  rcases hD v with h | ⟨u, hu, ha⟩
  · exact ⟨v, h, hv⟩
  · exact ⟨u, hu, hS u ha⟩

theorem n8 : ∀ u, T.Adj 8 u → u ∈ S1 := by decide
theorem n12 : ∀ u, T.Adj 12 u → u ∈ S2 := by decide
theorem n6 : ∀ u, T.Adj 6 u → u ∈ S3 := by decide
theorem n11 : ∀ u, T.Adj 11 u → u ∈ S4 := by decide

/-- One vertex from each of the four sets gives four distinct vertices. -/
theorem card_four : ∀ x1 ∈ S1, ∀ x2 ∈ S2, ∀ x3 ∈ S3, ∀ x4 ∈ S4,
    ({x1, x2, x3, x4} : Finset (Fin 13)).card = 4 := by decide

/-- The only such choice that dominates is `{1, 5, 6, 11}`. -/
theorem only_dom : ∀ x1 ∈ S1, ∀ x2 ∈ S2, ∀ x3 ∈ S3, ∀ x4 ∈ S4,
    IsDominating T {x1, x2, x3, x4} → ({x1, x2, x3, x4} : Finset (Fin 13)) = {1, 5, 6, 11} := by
  unfold IsDominating
  decide

theorem four_sub {D : Finset (Fin 13)} (hD : IsDominating T D) :
    ∃ x1 ∈ S1, ∃ x2 ∈ S2, ∃ x3 ∈ S3, ∃ x4 ∈ S4, ({x1, x2, x3, x4} : Finset (Fin 13)) ⊆ D := by
  obtain ⟨x1, h1, h1'⟩ := hit hD 8 S1 (by decide) n8
  obtain ⟨x2, h2, h2'⟩ := hit hD 12 S2 (by decide) n12
  obtain ⟨x3, h3, h3'⟩ := hit hD 6 S3 (by decide) n6
  obtain ⟨x4, h4, h4'⟩ := hit hD 11 S4 (by decide) n11
  refine ⟨x1, h1', x2, h2', x3, h3', x4, h4', ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem unique_min : HasUniqueMinDominatingSet T 4 := by
  refine ⟨fun D hD => ?_, ⟨{1, 5, 6, 11}, ⟨by unfold IsDominating; decide, by decide⟩, ?_⟩⟩
  · obtain ⟨x1, h1, x2, h2, x3, h3, x4, h4, hsub⟩ := four_sub hD
    calc 4 = ({x1, x2, x3, x4} : Finset (Fin 13)).card := (card_four x1 h1 x2 h2 x3 h3 x4 h4).symm
      _ ≤ D.card := Finset.card_le_card hsub
  · rintro D ⟨hD, hc⟩
    obtain ⟨x1, h1, x2, h2, x3, h3, x4, h4, hsub⟩ := four_sub hD
    have heq : ({x1, x2, x3, x4} : Finset (Fin 13)) = D :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc, card_four x1 h1 x2 h2 x3 h3 x4 h4])
    rw [← heq]
    exact only_dom x1 h1 x2 h2 x3 h3 x4 h4 (heq ▸ hD)

theorem colorable : T.Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun v => if v.val < 6 then (0 : Fin 2) else 1) (by
    intro v w h
    revert h; revert w; revert v
    decide)⟩

theorem no_isolated : ∀ v, ∃ u, T.Adj v u := by decide

theorem card_edges : T.edgeFinset.card = 22 := by
  have h := T.sum_degrees_eq_twice_card_edges
  have hs : ∑ v, T.degree v = 44 := by decide
  omega

theorem bound_val : bound 13 4 = 21 := by decide

end OMA.Disproof_arxiv_2511_01719

open OMA.Disproof_arxiv_2511_01719 OMA.S_arxiv_2511_01719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_01719.main) := by
  intro h
  have := h 13 4 (by norm_num) (by norm_num) T colorable no_isolated unique_min
  rw [card_edges, bound_val] at this
  omega
