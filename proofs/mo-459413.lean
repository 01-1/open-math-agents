import OMAStatements.S_mo_459413
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Order.Zorn

open OMA.S_mo_459413

private theorem exists_maximal_clique {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : G.IsClique s) : ∃ t, s ⊆ t ∧ Maximal G.IsClique t := by
  refine zorn_subset_nonempty {t | G.IsClique t} ?_ s hs
  intro chain hchain hordered _
  refine ⟨⋃₀ chain, (G.isClique_sUnion hordered.directedOn).mpr hchain, ?_⟩
  exact fun t ht => Set.subset_sUnion_of_mem ht

private theorem uniform_iff_wellCovered_compl {V : Type*} (G : SimpleGraph V) :
    UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have maximalCompl (s : Set V) : Maximal Gᶜ.IsIndepSet s ↔ Maximal G.IsClique s := by
    simp only [SimpleGraph.isMaximalIndepSet_iff, SimpleGraph.isMaximalClique_iff,
      SimpleGraph.isIndepSet_compl]
  constructor
  · intro h s hs t ht
    obtain ⟨u, htu, hu⟩ := exists_maximal_clique ((SimpleGraph.isIndepSet_compl G).mp ht)
    exact (Cardinal.mk_le_mk_of_subset htu).trans_eq (h u s hu ((maximalCompl s).mp hs))
  · intro h s t hs ht
    have hs' := (maximalCompl s).mpr hs
    have ht' := (maximalCompl t).mpr ht
    exact le_antisymm (h t ht' s hs'.prop) (h s hs' t ht'.prop)

private theorem maximalClique_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {s : Set V} (hs : Maximal G.IsClique s) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · obtain ⟨v⟩ := ‹Nonempty V›
    have h := hs.eq_of_subset (G.isClique_singleton v) (Set.empty_subset _)
    exact (Set.singleton_ne_empty v h.symm).elim
  · exact h

private theorem maximalClique_singleton {V : Type*} {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) : Maximal G.IsClique ({v} : Set V) := by
  refine ⟨G.isClique_singleton v, ?_⟩
  intro t ht hvt w hw
  by_contra h
  exact hv w (ht (hvt (Set.mem_singleton v)) hw (Ne.symm h))

private theorem maximalClique_pair {V : Type*} {G : SimpleGraph V} (h : G.CliqueFree 3)
    {a b : V} (hab : G.Adj a b) : Maximal G.IsClique ({a, b} : Set V) := by
  refine ⟨SimpleGraph.isClique_pair.mpr (fun _ => hab), ?_⟩
  intro t ht hsub w hw
  by_contra hw'
  have hne : w ≠ a ∧ w ≠ b := by simpa using hw'
  have ha : a ∈ t := hsub (by simp)
  have hb : b ∈ t := hsub (by simp)
  have haw : G.Adj a w := ht ha hw hne.1.symm
  have hbw : G.Adj b w := ht hb hw hne.2.symm
  exact (G.isIndepSet_neighborSet_of_triangleFree h a) hab haw hne.2.symm hbw

private theorem mk_pair {V : Type*} {a b : V} (hab : a ≠ b) :
    Cardinal.mk ({a, b} : Set V) = 2 := by
  rw [Cardinal.mk_insert (by simpa using hab), Cardinal.mk_singleton, one_add_one_eq_two]

private theorem uniform_iff_triangleFree {V : Type*} (G : SimpleGraph V)
    (htriangle : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  classical
  constructor
  · intro h
    by_cases he : G = ⊥
    · exact Or.inl he
    · apply Or.inr
      rw [SimpleGraph.eq_bot_iff_forall_not_adj] at he
      push Not at he
      obtain ⟨a, b, hab⟩ := he
      intro v hv
      have heq := h _ _ (maximalClique_singleton hv) (maximalClique_pair htriangle hab)
      rw [Cardinal.mk_singleton, mk_pair hab.ne] at heq
      exact (by decide : (1 : ℕ) ≠ 2) (Nat.cast_inj.mp heq)
  · intro h s t hs ht
    rcases isEmpty_or_nonempty V with hV | hV
    · have heq : s = t := by
        ext v
        exact isEmptyElim v
      rw [heq]
    · rcases h with rfl | h
      · have cardOne (u : Set V) (hu : Maximal (⊥ : SimpleGraph V).IsClique u) :
            Cardinal.mk u = 1 := by
          obtain ⟨a, ha⟩ := maximalClique_nonempty hu
          rw [(SimpleGraph.isClique_bot_iff.mp hu.prop).eq_singleton_of_mem ha,
            Cardinal.mk_singleton]
        exact (cardOne s hs).trans (cardOne t ht).symm
      · have cardTwo (u : Set V) (hu : Maximal G.IsClique u) : Cardinal.mk u = 2 := by
          rcases u.subsingleton_or_nontrivial with hsingle | ⟨a, ha, b, hb, hab⟩
          · obtain ⟨a, ha⟩ := maximalClique_nonempty hu
            obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
              simpa only [SimpleGraph.IsIsolated, not_forall, not_not] using h a
            have hsub : u ⊆ ({a, b} : Set V) := by
              rw [hsingle.eq_singleton_of_mem ha]
              simp
            rw [hu.eq_of_subset (SimpleGraph.isClique_pair.mpr (fun _ => hab)) hsub,
              mk_pair hab.ne]
          · have hsub : ({a, b} : Set V) ⊆ u := by
              simp [Set.insert_subset_iff, ha, hb]
            have hmax := maximalClique_pair htriangle (hu.prop ha hb hab)
            rw [(hmax.eq_of_subset hu.prop hsub).symm, mk_pair hab]
        exact (cardTwo s hs).trans (cardTwo t ht).symm

private def prism : SimpleGraph (Fin 3 × Fin 2) :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))

private instance : DecidableRel prism.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.1 ≠ w.1 ∧ v.2 = w.2) ∨ (v.2 ≠ w.2 ∧ v.1 = w.1)))

private theorem prism_vertexTransitive : VertexTransitive prism := by
  intro v w
  let e := Equiv.prodCongr (Equiv.swap v.1 w.1) (Equiv.swap v.2 w.2)
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro x y
    simp [prism, e, SimpleGraph.top_adj]
  · exact Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)

private theorem prism_degree (v : Fin 3 × Fin 2) : Nat.card (prism.neighborSet v) = 3 := by
  let origin : Fin 3 × Fin 2 := (0, 0)
  obtain ⟨e, rfl⟩ := prism_vertexTransitive origin v
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, e.degree_eq]
  exact (by decide : prism.degree ((0 : Fin 3), (0 : Fin 2)) = 3)

private theorem maximalClique_of_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (s : Finset V) (hs : G.IsClique (s : Set V))
    (hblocked : ∀ v : V, v ∈ s ∨ ∃ w : V, w ∈ s ∧ ¬ G.Adj v w) :
    Maximal G.IsClique (s : Set V) := by
  refine ⟨hs, ?_⟩
  intro t ht hsub v hv
  rcases hblocked v with h | ⟨w, hw, hne⟩
  · exact h
  · by_contra hv'
    have hvw : v ≠ w := fun he => hv' (he ▸ hw)
    exact hne (ht hv (hsub hw) hvw)

private theorem prism_not_uniform : ¬ UniformMaximalCliques prism := by
  let triangle : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
  let edge : Finset (Fin 3 × Fin 2) := {(0, 0), (0, 1)}
  have htriangle : Maximal prism.IsClique (triangle : Set (Fin 3 × Fin 2)) :=
    maximalClique_of_finset triangle (by decide) (by decide)
  have hedge : Maximal prism.IsClique (edge : Set (Fin 3 × Fin 2)) :=
    maximalClique_of_finset edge (by decide) (by decide)
  intro h
  have hEdgeCard : Cardinal.mk (edge : Set (Fin 3 × Fin 2)) = (2 : ℕ) :=
    Cardinal.mk_set_eq_nat_iff_finset.mpr ⟨edge, rfl, by decide⟩
  have hTriangleCard : Cardinal.mk (triangle : Set (Fin 3 × Fin 2)) = (3 : ℕ) :=
    Cardinal.mk_set_eq_nat_iff_finset.mpr ⟨triangle, rfl, by decide⟩
  have heq := hEdgeCard.symm.trans ((h _ _ hedge htriangle).trans hTriangleCard)
  exact (by decide : (2 : ℕ) ≠ 3) (Nat.cast_inj.mp heq)

theorem OMA.solution : type_of% @OMA.S_mo_459413.main :=
  ⟨fun _ G => ⟨uniform_iff_wellCovered_compl G, uniform_iff_triangleFree G⟩,
    ⟨prism, prism_degree, prism_vertexTransitive, prism_not_uniform⟩⟩
