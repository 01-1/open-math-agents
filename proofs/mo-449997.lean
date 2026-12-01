import OMAStatements.S_mo_449997

/-! Refutation of the Corollary: two K4 glued at a vertex (on Fin 7, 12 edges) are not rigid by the
count of Theorem 1 (the decomposition into the two K4 gives 5 + 5 = 10 < 11 = 2n - 3), yet the 12
edges split into two edge-disjoint spanning trees, so doubling any edge leaves two such trees. -/

namespace OMA.P_mo_449997

open OMA.S_mo_449997

/-- The first K4, on the vertices 0, 1, 2, 3. -/
abbrev KA : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b => a.val < 4 ∧ b.val < 4

/-- The second K4, on the vertices 3, 4, 5, 6. -/
abbrev KB : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b => 3 ≤ a.val ∧ 3 ≤ b.val

/-- Two K4 glued at the vertex 3. -/
abbrev GG : SimpleGraph (Fin 7) := KA ⊔ KB

/-- First spanning tree: the paths 3-0-1-2 and 3-4-5-6. -/
abbrev TA : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ [(3, 0), (0, 1), (1, 2), (3, 4), (4, 5), (5, 6)]

/-- Second spanning tree: 3-1, 3-2, 2-0 and 3-5, 3-6, 6-4. -/
abbrev TB : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ [(3, 1), (3, 2), (2, 0), (3, 5), (3, 6), (6, 4)]

lemma TA_tree : TA.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨3, ?_⟩
    have a30 : TA.Reachable 3 0 := SimpleGraph.Adj.reachable (by decide)
    have a01 : TA.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have a12 : TA.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have a34 : TA.Reachable 3 4 := SimpleGraph.Adj.reachable (by decide)
    have a45 : TA.Reachable 4 5 := SimpleGraph.Adj.reachable (by decide)
    have a56 : TA.Reachable 5 6 := SimpleGraph.Adj.reachable (by decide)
    intro w
    fin_cases w
    · exact a30
    · exact a30.trans a01
    · exact a30.trans (a01.trans a12)
    · exact SimpleGraph.Reachable.refl _
    · exact a34
    · exact a34.trans a45
    · exact a34.trans (a45.trans a56)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

lemma TB_tree : TB.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨3, ?_⟩
    have a31 : TB.Reachable 3 1 := SimpleGraph.Adj.reachable (by decide)
    have a32 : TB.Reachable 3 2 := SimpleGraph.Adj.reachable (by decide)
    have a20 : TB.Reachable 2 0 := SimpleGraph.Adj.reachable (by decide)
    have a35 : TB.Reachable 3 5 := SimpleGraph.Adj.reachable (by decide)
    have a36 : TB.Reachable 3 6 := SimpleGraph.Adj.reachable (by decide)
    have a64 : TB.Reachable 6 4 := SimpleGraph.Adj.reachable (by decide)
    intro w
    fin_cases w
    · exact a32.trans a20
    · exact a31
    · exact a32
    · exact SimpleGraph.Reachable.refl _
    · exact a36.trans a64
    · exact a35
    · exact a36
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

/-- A graph with two edge-disjoint spanning trees (as a simple graph) still has them after doubling
any edge. -/
lemma has_two_of_disjoint {V : Type*} (G T₁ T₂ : SimpleGraph V) (e : Sym2 V)
    (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (l₁ : ∀ a b, T₁.Adj a b → G.Adj a b) (l₂ : ∀ a b, T₂.Adj a b → G.Adj a b)
    (hd : ∀ a b, T₁.Adj a b → T₂.Adj a b → False) :
    HasTwoEdgeDisjointSpanningTrees (doubled G e) := by
  have e₁ : ∀ f, f ∈ T₁.edgeSet → f ∈ G.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | _ a b => exact l₁ a b
  have e₂ : ∀ f, f ∈ T₂.edgeSet → f ∈ G.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | _ a b => exact l₂ a b
  have e₃ : ∀ f, f ∈ T₁.edgeSet → f ∈ T₂.edgeSet → False := by
    intro f
    induction f using Sym2.ind with
    | _ a b => exact hd a b
  refine ⟨T₁, T₂, h₁, h₂, ?_⟩
  intro f
  unfold doubled
  by_cases ha : f ∈ T₁.edgeSet <;> by_cases hb : f ∈ T₂.edgeSet
  · exact (e₃ f ha hb).elim
  · have hg := e₁ f ha
    rw [if_pos ha, if_neg hb, if_pos hg]
    omega
  · have hg := e₂ f hb
    rw [if_neg ha, if_pos hb, if_pos hg]
    omega
  · rw [if_neg ha, if_neg hb]
    omega

lemma two_trees : ∀ e ∈ GG.edgeSet, HasTwoEdgeDisjointSpanningTrees (doubled GG e) := by
  intro e _
  exact has_two_of_disjoint GG TA TB e TA_tree TB_tree
    (by decide) (by decide) (by decide)

lemma support_KA : KA.support.ncard = 4 := by
  have h : KA.support = ↑(Finset.univ.filter fun v : Fin 7 => v.val < 4) := by
    ext v
    simp only [SimpleGraph.mem_support, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    revert v
    decide
  rw [h, Set.ncard_coe_finset]
  decide

lemma support_KB : KB.support.ncard = 4 := by
  have h : KB.support = ↑(Finset.univ.filter fun v : Fin 7 => 3 ≤ v.val) := by
    ext v
    simp only [SimpleGraph.mem_support, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    revert v
    decide
  rw [h, Set.ncard_coe_finset]
  decide

lemma not_rigid : ¬ IsRigidInPlane GG := by
  intro h
  have key := h 2 ![KA, KB] ?_ ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, support_KA,
      support_KB, Fintype.card_fin] at key
    norm_num at key
  · intro i
    fin_cases i
    · exact ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).mpr (show KA.Adj 0 1 by decide)⟩
    · exact ⟨s(3, 4), (SimpleGraph.mem_edgeSet _).mpr (show KB.Adj 3 4 by decide)⟩
  · ext a b
    simp only [SimpleGraph.iSup_adj, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, SimpleGraph.sup_adj]

-- Sanity controls for the definitions of the statement (they are not used by the disproof):
-- the pieces below show that IsRigidInPlane and HasTwoEdgeDisjointSpanningTrees behave as
-- intended on tiny graphs whose answer is known.

lemma supp_two {V : Type*} [Finite V] (H : SimpleGraph V) (h : H.edgeSet.Nonempty) :
    2 ≤ H.support.ncard := by
  obtain ⟨e, he⟩ := h
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := he
    have hsub : ({a, b} : Set V) ⊆ H.support := by
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨b, hab⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨a, hab.symm⟩
    calc 2 = ({a, b} : Set V).ncard := (Set.ncard_pair hab.ne).symm
      _ ≤ H.support.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

lemma supp_three {V : Type*} [Finite V] (H : SimpleGraph V) {a b c : V} (hab : H.Adj a b)
    (hac : H.Adj a c) (hbc : b ≠ c) : 3 ≤ H.support.ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ H.support := by
    intro x hx
    rcases hx with rfl | rfl | hx
    · exact ⟨b, hab⟩
    · exact ⟨a, hab.symm⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨a, hac.symm⟩
  calc 3 = ({a, b, c} : Set V).ncard :=
        (Set.ncard_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc, rfl⟩).symm
    _ ≤ H.support.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

theorem controls_K2 : IsRigidInPlane (⊤ : SimpleGraph (Fin 2)) := by
  intro k H hne hU
  have h1 : ∀ j, 1 ≤ 2 * ((H j).support.ncard : ℤ) - 3 := fun j => by
    have := supp_two (H j) (hne j)
    omega
  have hadj : ∃ i, (H i).Adj 0 1 := by
    have h : (⨆ i, H i).Adj 0 1 := by
      rw [hU]
      decide
    rw [SimpleGraph.iSup_adj] at h
    exact h
  obtain ⟨i, _⟩ := hadj
  have hle : 2 * ((H i).support.ncard : ℤ) - 3 ≤ ∑ j, (2 * ((H j).support.ncard : ℤ) - 3) :=
    Finset.single_le_sum (f := fun j => 2 * ((H j).support.ncard : ℤ) - 3)
      (fun j _ => by have := h1 j; omega) (Finset.mem_univ i)
  have hc : (2 * (Fintype.card (Fin 2) : ℤ) - 3) = 1 := by simp
  have := h1 i
  omega

theorem controls_K3 : IsRigidInPlane (⊤ : SimpleGraph (Fin 3)) := by
  intro k H hne hU
  have h1 : ∀ j, 1 ≤ 2 * ((H j).support.ncard : ℤ) - 3 := fun j => by
    have := supp_two (H j) (hne j)
    omega
  have hcov : ∀ a b : Fin 3, a ≠ b → ∃ i, (H i).Adj a b := by
    intro a b hab
    have h : (⨆ i, H i).Adj a b := by
      rw [hU]
      exact hab
    rw [SimpleGraph.iSup_adj] at h
    exact h
  have hsingle : ∀ i, 3 ≤ (H i).support.ncard →
      (3 : ℤ) ≤ ∑ j, (2 * ((H j).support.ncard : ℤ) - 3) := by
    intro i hi
    have hle : 2 * ((H i).support.ncard : ℤ) - 3 ≤ ∑ j, (2 * ((H j).support.ncard : ℤ) - 3) :=
      Finset.single_le_sum (f := fun j => 2 * ((H j).support.ncard : ℤ) - 3)
        (fun j _ => by have := h1 j; omega) (Finset.mem_univ i)
    have : (3 : ℤ) ≤ (H i).support.ncard := by exact_mod_cast hi
    omega
  have hgoal : (2 * (Fintype.card (Fin 3) : ℤ) - 3) = 3 := by simp
  rw [hgoal]
  obtain ⟨i01, h01⟩ := hcov 0 1 (by decide)
  obtain ⟨i02, h02⟩ := hcov 0 2 (by decide)
  obtain ⟨i12, h12⟩ := hcov 1 2 (by decide)
  by_cases c1 : i01 = i02
  · subst c1
    exact hsingle i01 (supp_three (H i01) h01 h02 (by decide))
  by_cases c2 : i01 = i12
  · subst c2
    exact hsingle i01 (supp_three (H i01) h01.symm h12 (by decide))
  by_cases c3 : i02 = i12
  · subst c3
    exact hsingle i02 (supp_three (H i02) h02.symm h12.symm (by decide))
  have hsub : ∑ j ∈ ({i01, i02, i12} : Finset (Fin k)), (2 * ((H j).support.ncard : ℤ) - 3) ≤
      ∑ j, (2 * ((H j).support.ncard : ℤ) - 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => by have := h1 j; omega)
  rw [Finset.sum_insert (by simp [c1, c2]), Finset.sum_insert (by simp [c3]),
    Finset.sum_singleton] at hsub
  have := h1 i01
  have := h1 i02
  have := h1 i12
  omega

theorem controls_one : IsRigidInPlane (⊥ : SimpleGraph (Fin 1)) := by
  intro k H hne hU
  have hk : IsEmpty (Fin k) := by
    refine ⟨fun i => ?_⟩
    obtain ⟨e, he⟩ := hne i
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (H i).Adj a b := he
      exact absurd (Subsingleton.elim a b) hab.ne
  simp

theorem controls_edgeless : ¬ IsRigidInPlane (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have := h 0 (fun _ => ⊥) (fun i => i.elim0) (by simp)
  simp at this

theorem controls_K2_doubled :
    HasTwoEdgeDisjointSpanningTrees (doubled (⊤ : SimpleGraph (Fin 2)) s(0, 1)) := by
  have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel
  refine ⟨⊤, ⊤, ht, ht, ?_⟩
  intro f
  induction f using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [doubled]

end OMA.P_mo_449997

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  exact OMA.P_mo_449997.not_rigid ((h 7 OMA.P_mo_449997.GG).2 OMA.P_mo_449997.two_trees)
