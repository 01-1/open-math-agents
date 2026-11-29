import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Reduction of the Triangle-Free Leaf (`R1.H2.R1.H2.R1.H1`) to `girth = 4` and `κ(G) ≥ 4`

Eliminates two major regimes of the triangle-free nonbipartite leaf `R1.H2.R1.H2.R1.H1`:
1. `5 ≤ G.girth` for all `3 ≤ vertexConnectivity G` (double-star bound `2 * κ ≤ tree ≤ κ + 2`).
2. `vertexConnectivity G = 3` for all finite graphs and any girth (induced `C₅` decomposition).

Splits the remaining `G.girth = 4` and `4 ≤ vertexConnectivity G` case into:
- `H1`: `G.girth = 4` and `vertexConnectivity G = 4`
- `H2`: `G.girth = 4` and `5 ≤ vertexConnectivity G`
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

private theorem induced_p6_bound {x0 x1 x2 x3 x4 x5 : V}
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3)
    (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (hn02 : ¬ G.Adj x0 x2) (hn03 : ¬ G.Adj x0 x3) (hn04 : ¬ G.Adj x0 x4) (hn05 : ¬ G.Adj x0 x5)
    (hn13 : ¬ G.Adj x1 x3) (hn14 : ¬ G.Adj x1 x4) (hn15 : ¬ G.Adj x1 x5)
    (hn24 : ¬ G.Adj x2 x4) (hn25 : ¬ G.Adj x2 x5) (hn35 : ¬ G.Adj x3 x5)
    (hne02 : x0 ≠ x2) (hne03 : x0 ≠ x3) (hne04 : x0 ≠ x4) (hne05 : x0 ≠ x5)
    (hne13 : x1 ≠ x3) (hne14 : x1 ≠ x4) (hne15 : x1 ≠ x5)
    (hne24 : x2 ≠ x4) (hne25 : x2 ≠ x5) (hne35 : x3 ≠ x5) :
    6 ≤ largestInducedTreeSize G := by
  have h4 := induced_p4_isTree h23 h34 h45 hn24 hn25 hn35 hne24 hne25 hne35
  have h1m : x1 ∉ ({x2, x3, x4, x5} : Finset V) := by
    simp [h12.ne, hne13, hne14, hne15]
  have h5 := h4.induce_insert_of_unique_adj h1m (mem_insert_self x2 _) h12 (by
    intro y hy h1y
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn13 h1y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn14 h1y).elim
    · rw [mem_singleton.mp hy] at h1y
      exact (hn15 h1y).elim)
  have h0m : x0 ∉ ({x1, x2, x3, x4, x5} : Finset V) := by
    simp [h01.ne, hne02, hne03, hne04, hne05]
  have h6 := h5.induce_insert_of_unique_adj h0m (mem_insert_self x1 _) h01 (by
    intro y hy h0y
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn02 h0y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn03 h0y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn04 h0y).elim
    · rw [mem_singleton.mp hy] at h0y
      exact (hn05 h0y).elim)
  have hcard : ({x0, x1, x2, x3, x4, x5} : Finset V).card = 6 := by
    rw [card_insert_of_notMem h0m, card_insert_of_notMem h1m,
      card_insert_of_notMem (by simp [h23.ne, hne24, hne25]),
      card_insert_of_notMem (by simp [h34.ne, hne35]),
      card_insert_of_notMem (by simp [h45.ne]), card_singleton]
  have hle := card_le_largestInducedTreeSize h6
  omega

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                have htri : G.IsNClique 3 {v i, v (i + 1), v (i + 2)} := by
                  refine ⟨?_, ?_⟩
                  · intro x hx y hy hne
                    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
                    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                    · exact (hne rfl).elim
                    · exact h1
                    · exact hadj
                    · exact h1.symm
                    · exact (hne rfl).elim
                    · exact h2
                    · exact hadj.symm
                    · exact h2.symm
                    · exact (hne rfl).elim
                  · have hne01 : v i ≠ v (i + 1) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne02 : v i ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne12 : v (i + 1) ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    rw [card_insert_of_notMem (by simp [hne01, hne02]),
                      card_insert_of_notMem (by simp [hne12]), card_singleton]
                exact htf {v i, v (i + 1), v (i + 2)} htri
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

private theorem tf_kappa_three_false [DecidableRel G.Adj]
    (hG : G.Connected)
    (hk : vertexConnectivity G = 3)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    False := by
  classical
  have ht5 : largestInducedTreeSize G ≤ 5 := by omega
  have ha5 : 5 ≤ G.indepNum := by omega
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_induced_c5 htf h5
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let Wc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
  let R : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, ¬ G.Adj x (v j)
  have hv_mem_Vc (i : Fin 5) : v i ∈ Vc i := by
    simp only [Vc, mem_filter, mem_univ, true_and]
    intro j
    rw [hv_adj i j]
    revert i j; decide
  have hpart (x : V) : (∃ i, x ∈ Vc i) ∨ (∃ i, x ∈ Wc i) ∨ x ∈ R := by
    have hno_adj (i : Fin 5) : ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
      rintro ⟨h1, h2⟩
      have h3 : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      have htri : G.IsNClique 3 {x, v i, v (i + 1)} := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hne
          simp only [mem_coe, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact h1
          · exact h2
          · exact h1.symm
          · exact (hne rfl).elim
          · exact h3
          · exact h2.symm
          · exact h3.symm
          · exact (hne rfl).elim
        · rw [card_insert_of_notMem (by simp [h1.ne, h2.ne]),
            card_insert_of_notMem (by simp [h3.ne]), card_singleton]
      exact htf _ htri
    by_cases h0 : G.Adj x (v 0) <;> by_cases h1 : G.Adj x (v 1) <;>
      by_cases h2 : G.Adj x (v 2) <;> by_cases h3 : G.Adj x (v 3) <;>
      by_cases h4 : G.Adj x (v 4)
    all_goals
      try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
      try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
      try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
      try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
      try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
    · left; refine ⟨1, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨4, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨0, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨2, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨0, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4] <;> decide
    · right; left; refine ⟨1, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨3, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨2, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨3, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨4, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; right; refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
  have hVc_ind (i : Fin 5) : G.IsIndepSet (Vc i : Set V) := by
    intro x hx y hy hne hxy
    have hx' : G.Adj x (v (i - 1)) := ((mem_filter.mp hx).2 (i - 1)).mpr (Or.inl rfl)
    have hy' : G.Adj y (v (i - 1)) := ((mem_filter.mp hy).2 (i - 1)).mpr (Or.inl rfl)
    exact isIndepSet_neighborSet_of_triangleFree G htf (v (i - 1)) hx'.symm hy'.symm hne hxy
  have hVc_pair (i : Fin 5) : (Vc (i - 1)).card + (Vc (i + 2)).card ≤ 3 := by
    let B : Finset V := {v i, v (i + 1)}
    have hBi : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
    have hBtree : (G.induce (B : Set V)).IsTree := induced_p2_isTree hBi
    have hBcard : B.card = 2 := by
      rw [card_insert_of_notMem (by simp [hBi.ne]), card_singleton]
    have hSB : Disjoint (Vc (i - 1)) B := by
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      have hx' := (mem_filter.mp hx).2
      rcases mem_insert.mp hxB with rfl | hxB
      · exact ((hx' i).mpr (Or.inr (by fin_cases i <;> decide))).ne rfl
      · rw [mem_singleton.mp hxB] at hx'
        have h2 := (hv_adj (i + 1) (i - 2)).mp ((hx' (i - 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        exact absurd h2 (by fin_cases i <;> decide)
    have hTB : Disjoint (Vc (i + 2)) B := by
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      have hx' := (mem_filter.mp hx).2
      rcases mem_insert.mp hxB with rfl | hxB
      · have h2 := (hv_adj i (i + 3)).mp ((hx' (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)))
        exact absurd h2 (by fin_cases i <;> decide)
      · rw [mem_singleton.mp hxB] at hx'
        exact ((hx' (i + 1)).mpr (Or.inl (by fin_cases i <;> decide))).ne rfl
    have hST : ∀ x ∈ Vc (i - 1), ∀ y ∈ Vc (i + 2), x ≠ y ∧ ¬ G.Adj x y := by
      intro x hx y hy
      have hx3 : G.Adj x (v (i + 3)) :=
        ((mem_filter.mp hx).2 (i + 3)).mpr (Or.inl (by fin_cases i <;> decide))
      have hy3 : G.Adj y (v (i + 3)) :=
        ((mem_filter.mp hy).2 (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
      have hne : x ≠ y := by
        rintro rfl
        have hxi : G.Adj x (v i) := ((mem_filter.mp hx).2 i).mpr (Or.inr (by fin_cases i <;> decide))
        exact absurd (((mem_filter.mp hy).2 i).mp hxi) (by fin_cases i <;> decide)
      exact ⟨hne, isIndepSet_neighborSet_of_triangleFree G htf (v (i + 3)) hx3.symm hy3.symm hne⟩
    have hSa : ∀ x ∈ Vc (i - 1), G.Adj x (v i) := fun x hx =>
      ((mem_filter.mp hx).2 i).mpr (Or.inr (by fin_cases i <;> decide))
    have hTa : ∀ y ∈ Vc (i + 2), G.Adj y (v (i + 1)) := fun y hy =>
      ((mem_filter.mp hy).2 (i + 1)).mpr (Or.inl (by fin_cases i <;> decide))
    have hSu : ∀ x ∈ Vc (i - 1), ∀ y ∈ B, G.Adj x y → y = v i := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · rw [mem_singleton.mp hy] at hxy
        exact absurd (((mem_filter.mp hx).2 (i + 1)).mp hxy) (by fin_cases i <;> decide)
    have hTv : ∀ x ∈ Vc (i + 2), ∀ y ∈ B, G.Adj x y → y = v (i + 1) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · exact absurd (((mem_filter.mp hx).2 i).mp hxy) (by fin_cases i <;> decide)
      · exact mem_singleton.mp hy
    have hle := leaf_sets_on_induced_tree B (Vc (i - 1)) (Vc (i + 2)) (v i) (v (i + 1))
      hBtree (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      hSB hTB (hVc_ind (i - 1)) (hVc_ind (i + 2)) hST hSa hTa hSu hTv
    omega
  have hVc_sum : ∑ j : Fin 5, (Vc j).card ≤ 7 := by
    have h0 : (Vc 4).card + (Vc 2).card ≤ 3 := hVc_pair 0
    have h1 : (Vc 0).card + (Vc 3).card ≤ 3 := hVc_pair 1
    have h2 : (Vc 1).card + (Vc 4).card ≤ 3 := hVc_pair 2
    have h3 : (Vc 2).card + (Vc 0).card ≤ 3 := hVc_pair 3
    have h4 : (Vc 3).card + (Vc 1).card ≤ 3 := hVc_pair 4
    simp only [Fin.sum_univ_five]
    omega
  let Vextra : Finset V := (univ : Finset (Fin 5)).biUnion fun j => (Vc j).erase (v j)
  have hVextra_card : Vextra.card ≤ 2 := by
    have h1 : Vextra.card ≤ ∑ j : Fin 5, ((Vc j).erase (v j)).card := card_biUnion_le
    have h2 : ∑ j : Fin 5, ((Vc j).erase (v j)).card = (∑ j : Fin 5, (Vc j).card) - 5 := by
      have hpos (j : Fin 5) : 1 ≤ (Vc j).card := card_pos.mpr ⟨v j, hv_mem_Vc j⟩
      have heq (j : Fin 5) : ((Vc j).erase (v j)).card = (Vc j).card - 1 :=
        card_erase_of_mem (hv_mem_Vc j)
      simp only [Fin.sum_univ_five, heq]
      have := hpos 0; have := hpos 1; have := hpos 2; have := hpos 3; have := hpos 4
      omega
    omega
  have hno_RW (r u : V) (i : Fin 5) (hr : r ∈ R) (hu : u ∈ Wc i) : ¬ G.Adj r u := by
    intro hru
    have hrn := (mem_filter.mp hr).2
    have hun := (mem_filter.mp hu).2
    have hne_rv (j : Fin 5) : r ≠ v j := by
      rintro rfl
      exact hrn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
    have hne_uv (j : Fin 5) : u ≠ v j := by
      rintro rfl
      have h1 := (hun (j - 1)).mp ((hv_adj j (j - 1)).mpr (Or.inr (by fin_cases j <;> decide)))
      have h2 := (hun (j + 1)).mp ((hv_adj j (j + 1)).mpr (Or.inl rfl))
      exact absurd (h1.trans h2.symm) (by fin_cases j <;> decide)
    have hp6 := induced_p6_bound hru ((hun i).mpr rfl)
      ((hv_adj i (i + 1)).mpr (Or.inl rfl))
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
      ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
      (hrn i) (hrn (i + 1)) (hrn (i + 2)) (hrn (i + 3))
      (fun h => absurd ((hun (i + 1)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hun (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hun (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
      (hne_rv i) (hne_rv (i + 1)) (hne_rv (i + 2)) (hne_rv (i + 3))
      (hne_uv (i + 1)) (hne_uv (i + 2)) (hne_uv (i + 3))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    omega
  have hR_empty : R = ∅ := by
    by_contra hRne
    have hRnon : R.Nonempty := nonempty_iff_ne_empty.mpr hRne
    have hRuniv : R ≠ univ := by
      intro he
      have hv0R : v 0 ∈ R := he ▸ mem_univ (v 0)
      exact (mem_filter.mp hv0R).2 1 ((hv_adj 0 1).mpr (Or.inl rfl))
    obtain ⟨u, huR, r, hrR, hur⟩ := hG.exists_adj_finset_compl hRnon hRuniv
    have hu_Vc : ∃ i, u ∈ Vc i := by
      rcases hpart u with h | ⟨i, hi⟩ | h
      · exact h
      · exact (hno_RW r u i hrR hi hur.symm).elim
      · exact (huR h).elim
    obtain ⟨i, hui⟩ := hu_Vc
    have hsub : G.neighborFinset r ⊆ Vextra := by
      intro x hx
      have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp hx
      have hx_not_R : x ∉ R := by
        intro hxR
        have hrn := (mem_filter.mp hrR).2
        have hxn := (mem_filter.mp hxR).2
        have hun := (mem_filter.mp hui).2
        have hxu : ¬ G.Adj x u :=
          isIndepSet_neighborSet_of_triangleFree G htf r hrx hur.symm
            (fun h => huR (h ▸ hxR))
        have hne_xv (j : Fin 5) : x ≠ v j := by
          rintro rfl; exact hxn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
        have hne_rv (j : Fin 5) : r ≠ v j := by
          rintro rfl; exact hrn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
        have hne_uv (j : Fin 5) (hj : j ≠ i) : u ≠ v j := by
          rintro rfl
          have h1' := (hun (j - 1)).mp ((hv_adj j (j - 1)).mpr (Or.inr (by fin_cases j <;> decide)))
          have h2' := (hun (j + 1)).mp ((hv_adj j (j + 1)).mpr (Or.inl rfl))
          exact absurd (And.intro hj (And.intro h1' h2')) (by fin_cases i <;> fin_cases j <;> decide)
        have hp6 := induced_p6_bound hrx.symm hur.symm
          ((hun (i - 1)).mpr (Or.inl rfl))
          ((hv_adj (i - 1) (i - 2)).mpr (Or.inr (by fin_cases i <;> decide)))
          ((hv_adj (i - 2) (i - 3)).mpr (Or.inr (by fin_cases i <;> decide)))
          hxu (hxn (i - 1)) (hxn (i - 2)) (hxn (i - 3))
          (hrn (i - 1)) (hrn (i - 2)) (hrn (i - 3))
          (fun h => absurd ((hun (i - 2)).mp h) (by fin_cases i <;> decide))
          (fun h => absurd ((hun (i - 3)).mp h) (by fin_cases i <;> decide))
          (fun h => absurd ((hv_adj (i - 1) (i - 3)).mp h) (by fin_cases i <;> decide))
          (fun h => huR (h ▸ hxR))
          (hne_xv (i - 1)) (hne_xv (i - 2)) (hne_xv (i - 3))
          (hne_rv (i - 1)) (hne_rv (i - 2)) (hne_rv (i - 3))
          (hne_uv (i - 2) (by fin_cases i <;> decide))
          (hne_uv (i - 3) (by fin_cases i <;> decide))
          (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        omega
      rcases hpart x with ⟨j, hxj⟩ | ⟨j, hxj⟩ | hxR
      · refine mem_biUnion.mpr ⟨j, mem_univ j, mem_erase.mpr ⟨?_, hxj⟩⟩
        rintro rfl
        exact (mem_filter.mp hrR).2 j hrx
      · exact (hno_RW r x j hrR hxj hrx).elim
      · exact (hx_not_R hxR).elim
    have hdeg := connectivity_le_neighbor_card (G := G) r
    have hle := card_le_card hsub
    omega
  obtain ⟨I, hImax⟩ := G.maximumIndepSet_exists
  have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hImax
  have hIind : G.IsIndepSet (I : Set V) := hImax.isIndepSet
  let C5 : Finset V := univ.image v
  let I' : Finset V := I \ C5
  have hIC5 : (I ∩ C5).card ≤ 2 := by
    let idx : Finset (Fin 5) := univ.filter fun i => v i ∈ I
    have hmap : idx.image v = I ∩ C5 := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, C5, idx]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
    rw [← hmap, card_image_of_injective _ hv_inj]
    have hno_adj (i : Fin 5) : ¬ (i ∈ idx ∧ i + 1 ∈ idx) := by
      rintro ⟨h1, h2⟩
      have h1' : v i ∈ I := (mem_filter.mp h1).2
      have h2' : v (i + 1) ∈ I := (mem_filter.mp h2).2
      have hadj : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      exact hIind h1' h2' hadj.ne hadj
    by_cases h0 : (0 : Fin 5) ∈ idx <;> by_cases h1 : (1 : Fin 5) ∈ idx <;>
      by_cases h2 : (2 : Fin 5) ∈ idx <;> by_cases h3 : (3 : Fin 5) ∈ idx <;>
      by_cases h4 : (4 : Fin 5) ∈ idx
    all_goals
      try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
      try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
      try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
      try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
      try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
    all_goals
      have hsub : idx.card = ∑ i : Fin 5, if i ∈ idx then 1 else 0 := by
        simp
      rw [hsub, Fin.sum_univ_five]
      simp [h0, h1, h2, h3, h4]
  let Li (i : Fin 5) : Finset V :=
    I'.filter fun x =>
      x ∈ Vc i ∨ x ∈ Vc (i + 3) ∨
      x ∈ Wc i ∨ x ∈ Wc (i + 1) ∨ x ∈ Wc (i + 2) ∨ x ∈ Wc (i + 3)
  have hLi_card (i : Fin 5) : (Li i).card ≤ 1 := by
    let P : Finset V := {v i, v (i + 1), v (i + 2), v (i + 3)}
    have hPtree : (G.induce (P : Set V)).IsTree :=
      induced_p4_isTree
        ((hv_adj i (i + 1)).mpr (Or.inl rfl))
        ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have hPcard : P.card = 4 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_singleton]
            exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hdis : Disjoint (Li i) P := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxI' : x ∈ I' := (mem_filter.mp hx).1
      have hxNotC5 : x ∉ C5 := (mem_sdiff.mp hxI').2
      apply hxNotC5
      simp only [P, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have hLi_ind : G.IsIndepSet (Li i : Set V) :=
      hIind.mono (fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1)
    have huniq : ∀ x ∈ Li i, ∃ w ∈ P, G.Adj x w ∧ ∀ y ∈ P, G.Adj x y → y = w := by
      intro x hx
      have hcond := (mem_filter.mp hx).2
      rcases hcond with h | h | h | h | h | h
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), mem_insert_of_mem (mem_insert_self _ _),
          (hx' (i + 1)).mpr (Or.inr rfl), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hx' (i + 2)).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
          (hx' (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hx' (i + 1)).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v i, mem_insert_self _ _, (hx' i).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), mem_insert_of_mem (mem_insert_self _ _),
          (hx' (i + 1)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
          (hx' (i + 2)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 3),
          mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
          (hx' (i + 3)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves P (Li i) hPtree hdis hLi_ind huniq
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPcard] at hle
    omega
  have hI'_card : I'.card ≤ 2 := by
    have hsum_le : ∑ i : Fin 5, (Li i).card ≤ 5 := by
      calc ∑ i : Fin 5, (Li i).card
          ≤ ∑ _i : Fin 5, 1 := sum_le_sum fun i _ => hLi_card i
        _ = 5 := by simp
    have hdouble : 2 * I'.card ≤ ∑ i : Fin 5, (Li i).card := by
      have hrewrite : ∑ i : Fin 5, (Li i).card =
          ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
        calc ∑ i : Fin 5, (Li i).card
            = ∑ i : Fin 5, ∑ x ∈ Li i, 1 := by simp_rw [card_eq_sum_ones]
          _ = ∑ i : Fin 5, ∑ x ∈ I', if x ∈ Li i then 1 else 0 := by
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_filter]
              refine sum_congr ?_ fun _ _ => rfl
              ext x; simp only [mem_filter]
              exact ⟨fun hx => ⟨(mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
          _ = ∑ x ∈ I', ∑ i : Fin 5, if x ∈ Li i then 1 else 0 := sum_comm
          _ = ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
              refine sum_congr rfl fun x _ => ?_
              rw [← sum_filter, card_eq_sum_ones]
      rw [hrewrite]
      calc 2 * I'.card = ∑ _x ∈ I', 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
          refine sum_le_sum fun x hx => ?_
          rcases hpart x with ⟨j, hxj⟩ | ⟨j, hxj⟩ | hxR
          · have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ Li i :=
              mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inl hxj⟩⟩
            have h2 : j + 2 ∈ univ.filter fun i : Fin 5 => x ∈ Li i := by
              refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inl ?_)⟩⟩
              have heq : (j + 2) + 3 = j := by fin_cases j <;> decide
              rwa [heq]
            have hne : j ≠ j + 2 := by fin_cases j <;> decide
            have hsub : ({j, j + 2} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ Li i := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact h1
              · rw [mem_singleton.mp ha]; exact h2
            calc 2 = ({j, j + 2} : Finset (Fin 5)).card := by
                  rw [card_insert_of_notMem (by simp [hne]), card_singleton]
              _ ≤ _ := card_le_card hsub
          · have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ Li i :=
              mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inl hxj))⟩⟩
            have h2 : j - 1 ∈ univ.filter fun i : Fin 5 => x ∈ Li i := by
              refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩⟩
              have heq : (j - 1) + 1 = j := by fin_cases j <;> decide
              rwa [heq]
            have hne : j ≠ j - 1 := by fin_cases j <;> decide
            have hsub : ({j, j - 1} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ Li i := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact h1
              · rw [mem_singleton.mp ha]; exact h2
            calc 2 = ({j, j - 1} : Finset (Fin 5)).card := by
                  rw [card_insert_of_notMem (by simp [hne]), card_singleton]
              _ ≤ _ := card_le_card hsub
          · rw [hR_empty] at hxR; exact (notMem_empty x hxR).elim
    omega
  have hsplit : I.card = (I \ C5).card + (I ∩ C5).card := (card_sdiff_add_card_inter I C5).symm
  change I.card = I'.card + (I ∩ C5).card at hsplit
  omega

omit [Fintype V] [DecidableEq V] in
/-- A triangle-free graph containing a 5-cycle has girth `4` or `≥ 5`. -/
private theorem girth_eq_four_or_ge_five
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    G.girth = 4 ∨ 5 ≤ G.girth := by
  obtain ⟨a, p, hp, _⟩ := h5
  have hnotAcyc : ¬ G.IsAcyclic := fun h => h p hp
  have h3 : 3 ≤ G.girth := G.three_le_girth hnotAcyc
  by_cases hg3 : G.girth = 3
  · exfalso
    obtain ⟨x, q, hq, hqlen⟩ := G.exists_girth_eq_length.mpr hnotAcyc
    have hqlen : q.length = 3 := by omega
    cases q with
    | nil => simp at hqlen
    | @cons _ y _ hxy q1 =>
      cases q1 with
      | nil => simp at hqlen
      | @cons _ z _ hyz q2 =>
        cases q2 with
        | nil => simp at hqlen
        | @cons _ w _ hzw q3 =>
          cases q3 with
          | cons _ _ => simp at hqlen
          | nil =>
            exact isIndepSet_neighborSet_of_triangleFree G htf x hxy hzw.symm hyz.ne hyz
  · omega

/-- Any triangle-free graph with `3 ≤ κ(G)`, `largestInducedTreeSize G - 2 ≤ κ(G)`,
a 5-cycle, and `5 ≤ G.girth` is vacuous: any edge gives a double-star induced tree of size
`deg(u) + deg(v) ≥ 2 * κ(G) > κ(G) + 2`. -/
private theorem tf_girth_ge_five_false [DecidableRel G.Adj]
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5)
    (hg5 : 5 ≤ G.girth) : False := by
  classical
  obtain ⟨v, _, hv_adj⟩ := exists_induced_c5 htf h5
  let u := v 0
  let w := v 1
  have huw : G.Adj u w := (hv_adj 0 1).mpr (Or.inl rfl)
  let P : Finset V := {u, w}
  have hPtree : (G.induce (P : Set V)).IsTree := by
    have hPcard : P.card = 2 := by
      rw [card_insert_of_notMem (by simp [huw.ne]), card_singleton]
    have hconn : (G.induce (P : Set V)).Connected := by
      have : Nonempty ↥(P : Set V) := ⟨⟨u, mem_insert_self _ _⟩⟩
      refine Connected.mk fun x y => ?_
      have hx : x.val = u ∨ x.val = w := by simpa [P] using x.property
      have hy : y.val = u ∨ y.val = w := by simpa [P] using y.property
      let xu : ↥(P : Set V) := ⟨u, mem_insert_self _ _⟩
      let xw : ↥(P : Set V) := ⟨w, mem_insert_of_mem (mem_singleton_self _)⟩
      have hadj : (G.induce (P : Set V)).Adj xu xw := huw
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      · have h1 : x = xu := Subtype.ext hx
        have h2 : y = xw := Subtype.ext hy
        rw [h1, h2]; exact hadj.reachable
      · have h1 : x = xw := Subtype.ext hx
        have h2 : y = xu := Subtype.ext hy
        rw [h1, h2]; exact hadj.symm.reachable
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
    have hacyc : (G.induce (P : Set V)).IsAcyclic := by
      intro x p hp
      have h3 := hp.three_le_length
      have hlen : p.support.tail.length ≤ Fintype.card ↥(P : Set V) :=
        List.Nodup.length_le_card hp.support_nodup
      have hcard_coe : Fintype.card ↥(P : Set V) = 2 := by
        simpa [Fintype.card_coe] using hPcard
      have htail : p.support.tail.length = p.length := by
        rw [List.length_tail, Walk.length_support]; omega
      omega
    exact ⟨hconn, hacyc⟩
  let Lu : Finset V := (G.neighborFinset u).erase w
  let Lw : Finset V := (G.neighborFinset w).erase u
  let L : Finset V := Lu ∪ Lw
  have hdis_LuLw : Disjoint Lu Lw := by
    refine Finset.disjoint_left.mpr fun x hxu hxw => ?_
    have h1 : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
    have h2 : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
    exact isIndepSet_neighborSet_of_triangleFree G htf u huw h1 h2.ne h2
  have hdis_LP : Disjoint L P := by
    refine Finset.disjoint_left.mpr fun x hx hxP => ?_
    simp only [P, mem_insert, mem_singleton] at hxP
    rcases mem_union.mp hx with hxu | hxw
    · rcases hxP with rfl | rfl
      · exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (mem_erase.mp hxu).2)
      · exact (mem_erase.mp hxu).1 rfl
    · rcases hxP with rfl | rfl
      · exact (mem_erase.mp hxw).1 rfl
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (mem_erase.mp hxw).2)
  have hLind : G.IsIndepSet (L : Set V) := by
    intro x hx y hy hne hxy
    have hx' : x ∈ L := hx
    have hy' : y ∈ L := hy
    rcases mem_union.mp hx' with hxu | hxw <;> rcases mem_union.mp hy' with hyu | hyw
    · exact isIndepSet_neighborSet_of_triangleFree G htf u
        ((G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2)
        ((G.mem_neighborFinset u y).mp (mem_erase.mp hyu).2) hne hxy
    · have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (mem_erase.mp hyw).2
      have hxw_ne : x ≠ w := (mem_erase.mp hxu).1
      have hyu_ne : y ≠ u := (mem_erase.mp hyw).1
      let q : G.Walk u u := .cons hux (.cons hxy (.cons hwy.symm (.cons huw.symm .nil)))
      have hq : q.IsCycle := by
        apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
        change [x, y, w, u].Nodup
        simp [hne, hxw_ne, hux.ne.symm, hwy.ne.symm, hyu_ne, huw.ne.symm]
      have hle : G.girth ≤ 4 := G.girth_le_length hq
      omega
    · have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
      have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_erase.mp hyu).2
      have hxu_ne : x ≠ u := (mem_erase.mp hxw).1
      have hyw_ne : y ≠ w := (mem_erase.mp hyu).1
      let q : G.Walk u u := .cons huy (.cons hxy.symm (.cons hwx.symm (.cons huw.symm .nil)))
      have hq : q.IsCycle := by
        apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
        change [y, x, w, u].Nodup
        simp [hne.symm, hyw_ne, huy.ne.symm, hwx.ne.symm, hxu_ne, huw.ne.symm]
      have hle : G.girth ≤ 4 := G.girth_le_length hq
      omega
    · exact isIndepSet_neighborSet_of_triangleFree G htf w
        ((G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2)
        ((G.mem_neighborFinset w y).mp (mem_erase.mp hyw).2) hne hxy
  have huniq : ∀ x ∈ L, ∃ z ∈ P, G.Adj x z ∧ ∀ y ∈ P, G.Adj x y → y = z := by
    intro x hx
    rcases mem_union.mp hx with hxu | hxw
    · have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
      refine ⟨u, mem_insert_self _ _, hux.symm, fun y hy hxy => ?_⟩
      simp only [P, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htf u huw hux hxy.ne.symm hxy.symm).elim
    · have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
      refine ⟨w, mem_insert_of_mem (mem_singleton_self _), hwx.symm, fun y hy hxy => ?_⟩
      simp only [P, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htf w huw.symm hwx hxy.ne.symm hxy.symm).elim
      · rfl
  have htree := tree_add_unique_leaves P L hPtree hdis_LP hLind huniq
  have hle := card_le_largestInducedTreeSize htree
  have hPcard : P.card = 2 := by
    rw [card_insert_of_notMem (by simp [huw.ne]), card_singleton]
  have hLu : Lu.card + 1 = (G.neighborFinset u).card :=
    card_erase_add_one ((G.mem_neighborFinset u w).mpr huw)
  have hLw : Lw.card + 1 = (G.neighborFinset w).card :=
    card_erase_add_one ((G.mem_neighborFinset w u).mpr huw.symm)
  have hdu := connectivity_le_neighbor_card (G := G) u
  have hdw := connectivity_le_neighbor_card (G := G) w
  rw [card_union_of_disjoint hdis_LP.symm, card_union_of_disjoint hdis_LuLw, hPcard] at hle
  omega

end

/-- Remaining open subgoal 1: triangle-free nonbipartite case with `girth = 4` and `κ(G) = 4`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → vertexConnectivity G = 4 →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Remaining open subgoal 2: triangle-free nonbipartite case with `girth = 4` and `κ(G) ≥ 5`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main :
    H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hk4 hge5 V _ _ G hG hGc hk halpha ht hscatter hbi htf h5
  rcases girth_eq_four_or_ge_five htf h5 with hg4 | hg5
  · by_cases hk3 : vertexConnectivity G = 3
    · exact (tf_kappa_three_false hG hk3 halpha ht htf h5).elim
    · by_cases h4 : vertexConnectivity G = 4
      · exact hk4 G hG hGc h4 halpha ht hscatter hbi htf hg4 h5
      · exact hge5 G hG hGc (by omega) halpha ht hscatter hbi htf hg4 h5
  · exact (tf_girth_ge_five_false hk ht htf h5 hg5).elim

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2
