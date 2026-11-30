import FormalConjectures.ErdosProblems.«64»
import Mathlib

/-!
# Structural reduction for Erdős Problem 64

The degree count formalizes Ducoffe and Dumitru, arXiv:2609.28594,
Lemma 3.5 and Theorem 3.7. The cubic bipartite case uses parity of
neighborhood counts, length doubling, and completion by a bridge.
-/

/-
# The high-vertex contraction for Erdős Problem 64

The contraction and degree count follow Ducoffe and Dumitru, arXiv:2609.28594,
Lemma 3.5 and Theorem 3.7. Cycle lifting generalizes the equality-case construction
in the merged reduction Erdos64.erdos_64.R4.H1.R1.
-/

namespace Erdos64HighVertices

open SimpleGraph Finset
open scoped Classical

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

/-- The contraction joins two high vertices with a common cubic neighbor. -/
theorem exists_high_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ Q : SimpleGraph {v : V // 3 < G.degree v}, ∀ x y,
      Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val := by
  let Q : SimpleGraph {v : V // 3 < G.degree v} := {
    Adj := fun x y => x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val
    symm := ⟨fun _ _ ⟨ne, u, deg, ux, uy⟩ => ⟨ne.symm, u, deg, uy, ux⟩⟩
    loopless := ⟨fun _ ⟨ne, _⟩ => ne rfl⟩
  }
  exact ⟨Q, fun _ _ => Iff.rfl⟩

/-- A cubic vertex with a cubic neighbor can meet at most two high vertices. -/
theorem highNeighbors_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (u : V) (hu : G.degree u = 3) : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2 := by
  obtain ⟨v, huv, hv⟩ := nbr u hu
  have hsub : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) ⊆ (G.neighborFinset u).erase v := by
    intro x hx
    obtain ⟨hux, hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => by rw [e, hv] at hx; omega, hux⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    G.card_neighborFinset_eq_degree, hu] at h

/-- Every cycle in the high-vertex graph lifts to a cycle of twice its length. -/
theorem lift_high_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (Q : SimpleGraph {v : V // 3 < G.degree v})
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2 * m) ⊑ G := by
  let H := Finset.univ.filter (fun v : V => 3 < G.degree v)
  have htwo' (u : V) (hu : G.degree u = 3) :
      (G.neighborFinset u ∩ H).card ≤ 2 := by
    have heq : G.neighborFinset u ∩ H = ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) := by
      ext v
      simp [H]
    simpa only [heq] using htwo u hu
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have hstep : ∀ i : Fin m, Q.Adj (c i) (c (i + 1)) := by
    intro i
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hmid_ex : ∀ i : Fin m, ∃ u : V, G.degree u = 3 ∧ G.Adj u (c i).1 ∧ G.Adj u (c (i + 1)).1 :=
    fun i => ((hQ _ _).mp (hstep i)).2
  let mid : Fin m → V := fun i => Classical.choose (hmid_ex i)
  have hmid_spec : ∀ i : Fin m, G.degree (mid i) = 3 ∧ G.Adj (mid i) (c i).1 ∧ G.Adj (mid i) (c (i + 1)).1 :=
    fun i => Classical.choose_spec (hmid_ex i)
  have hmid_inj : Function.Injective mid := by
    intro i j hij
    have hci_ne : (c i).1 ≠ (c (i + 1)).1 := fun h => (hstep i).ne (Subtype.ext h)
    have hsub : ({(c i).1, (c (i + 1)).1} : Finset V) ⊆ G.neighborFinset (mid i) ∩ H := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c i).2⟩⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (i + 1)).2⟩⟩
    have heq_set : ({(c i).1, (c (i + 1)).1} : Finset V) = G.neighborFinset (mid i) ∩ H :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hci_ne]
        exact htwo' (mid i) (hmid_spec i).1)
    have hcj_mem : (c j).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c j).2⟩⟩
    have hcj1_mem : (c (j + 1)).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (j + 1)).2⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcj_mem hcj1_mem
    rcases hcj_mem with h1 | h1
    · exact (c.injective (Subtype.ext h1)).symm
    · have hj1 : j = i + 1 := c.injective (Subtype.ext h1)
      rcases hcj1_mem with h2 | h2
      · have hj2 : j + 1 = i := c.injective (Subtype.ext h2)
        have h20 : (1 : Fin m) + 1 = 0 := by
          have hadd : i + (1 + 1) = i + 0 := by rw [← add_assoc, ← hj1, hj2, add_zero]
          exact add_left_cancel hadd
        have hv : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val h20
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at hv
        omega
      · have hj2 : j + 1 = i + 1 := c.injective (Subtype.ext h2)
        have h10 : (1 : Fin m) = 0 := by
          have : j + 1 = j + 0 := by rw [hj2, ← hj1, add_zero]
          exact add_left_cancel this
        have hv : (1 : Fin m).val = 0 := congrArg Fin.val h10
        rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
        omega
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then (c idx).1 else mid idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := c.injective (Subtype.ext hab)
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · have hdeg_a := (c ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      have hdeg_b := (hmid_spec ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      rw [hab] at hdeg_a; omega
    · have hdeg_a := (hmid_spec ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      have hdeg_b := (c ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      rw [hab] at hdeg_a; omega
    · have hidx := hmid_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact (hmid_spec _).2.1.symm
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact (hmid_spec _).2.2
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact (hmid_spec _).2.2
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- If all smaller graphs of minimum degree three have a dyadic cycle, the
high-vertex graph of a counterexample has no subgraph of minimum degree three. -/
theorem high_subgraph_has_low_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (cubic : ∃ u, G.degree u = 3)
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (R : SimpleGraph {v : V // 3 < G.degree v})
    (hR : ∀ x y, R.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {W : Type} [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (subgraph : Q ⊑ R) : Q.minDegree ≤ 2 := by
  obtain ⟨u, hu⟩ := cubic
  have high_lt : Fintype.card {v : V // 3 < G.degree v} < Fintype.card V :=
    Fintype.card_subtype_lt (x := u) (by omega)
  have small : Fintype.card W < Fintype.card V := by
    obtain ⟨f⟩ := subgraph
    exact (Fintype.card_le_of_injective f f.injective).trans_lt high_lt
  by_contra! hmin
  obtain ⟨k, hk, hcycle⟩ := smaller W Q small (by omega)
  have hpow : 3 ≤ 2 ^ k := by
    exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hlift := lift_high_cycle G htwo R hR hpow (hcycle.trans subgraph)
  apply noCycle (k + 1) (by omega)
  rwa [pow_succ, Nat.mul_comm]

/-- A graph with no subgraph of minimum degree three has at most 2n−3 edges
when it has at least two vertices. -/
theorem edge_bound_of_low_degree :
    ∀ (n : ℕ) (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
      Fintype.card V = n → 2 ≤ n →
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        K ⊑ Q → K.minDegree ≤ 2) → Q.edgeFinset.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V fin Q dec hcard hn low
    classical
    by_cases hsmall : n = 2
    · rw [hsmall] at hcard ⊢
      have h := Q.card_edgeFinset_le_card_choose_two
      rw [hcard] at h
      exact h
    let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := Q.exists_minimal_degree_vertex
    have hd : Q.degree v ≤ 2 := hv.ge.trans (low V Q IsContained.rfl)
    let S : Set V := {v}ᶜ
    let R := Q.induce S
    have cardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_of_finset' (p := S) (univ.erase v) (by simp [S]),
        card_erase_of_mem (mem_univ v), card_univ, hcard]
    have eR : R ⊑ Q := ⟨(SimpleGraph.Embedding.induce S).toCopy⟩
    have hR := ih (n - 1) (by omega) S R cardS (by omega)
      (fun W _ K _ eK => low W K (eK.trans eR))
    have reduced : R.edgeFinset.card = Q.edgeFinset.card - Q.degree v := by
      change (Q.induce ({v} : Set V)ᶜ).edgeFinset.card = _
      rw [Q.card_edgeFinset_induce_compl_singleton, Q.card_edgeFinset_deleteIncidenceSet]
    omega

/-- Each cubic vertex with two high neighbors supplies a different edge of
the contraction whenever the original graph has no square. -/
theorem two_high_count_le_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (no4 : ¬ cycleGraph 4 ⊑ G)
    (Q : SimpleGraph {v : V // 3 < G.degree v}) [DecidableRel Q.Adj]
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val) :
    ((univ.filter (fun u : V => G.degree u = 3)).filter
      (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)).card ≤ Q.edgeFinset.card := by
  classical
  let L₂ := (univ.filter (fun u : V => G.degree u = 3)).filter
    (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)
  let H := {v : V // 3 < G.degree v}
  have neighbors (u : L₂) : ∃ a b : H, a ≠ b ∧ G.Adj u.val a.val ∧ G.Adj u.val b.val := by
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp u.property).2
    have ha : a ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    have hb : b ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    obtain ⟨haG, haH⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbG, hbH⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨a, haH⟩, ⟨b, hbH⟩, fun h => hab (congrArg Subtype.val h),
      (G.mem_neighborFinset ..).mp haG, (G.mem_neighborFinset ..).mp hbG⟩
  choose a b hab ha hb using neighbors
  let f : L₂ → Q.edgeFinset := fun u =>
    ⟨s(a u, b u), mem_edgeFinset.mpr (Q.mem_edgeSet.mpr ((hQ _ _).mpr
      ⟨hab u, u.val, (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2, ha u, hb u⟩))⟩
  change L₂.card ≤ Q.edgeFinset.card
  apply Finset.card_le_card_of_injective (f := f)
  intro u v huv
  have hedge : s(a u, b u) = s(a v, b v) := congrArg Subtype.val huv
  by_contra! hne
  have hneVal : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have neAB : (a u).val ≠ (b u).val := fun h => hab u (Subtype.ext h)
  have ha' : G.Adj v.val (a u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨h, _⟩ | ⟨h, _⟩
    · simpa only [h] using ha v
    · simpa only [h] using hb v
  have hb' : G.Adj v.val (b u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨_, h⟩ | ⟨_, h⟩
    · simpa only [h] using hb v
    · simpa only [h] using ha v
  exact no4 (square_of_four (ha u).symm (hb u) hb'.symm ha' neAB hneVal)

/-- A square-free graph of minimum degree three with a vertex of degree at
least four has at least six vertices. -/
theorem six_le_card_of_high_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree) (no4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hdv : 3 < G.degree v) : 6 ≤ Fintype.card V := by
  classical
  have neighbor_subset (x : V) : G.neighborFinset x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp hy).ne.symm, mem_univ y⟩
  have hle := card_le_card (neighbor_subset v)
  rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ] at hle
  by_contra! small
  have hv : G.neighborFinset v = univ.erase v := by
    apply eq_of_subset_of_card_le (neighbor_subset v)
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ]
    omega
  have allAdj (w : V) (hw : w ≠ v) : G.Adj v w := by
    apply (G.mem_neighborFinset ..).mp
    rw [hv]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have hnonempty : (G.neighborFinset v).Nonempty :=
    card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨a, ha⟩ := hnonempty
  have va := (G.mem_neighborFinset ..).mp ha
  have hga (x : V) : 2 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset a).card by
    have := hga a; omega) v
  have ab := (G.mem_neighborFinset ..).mp hb
  have five : 1 < ((G.neighborFinset b).erase v).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr (allAdj b hbv).symm)]
    have := hga b
    omega
  obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne five a
  obtain ⟨hcv, hcG⟩ := mem_erase.mp hc
  exact no4 (square_of_four va ab ((G.mem_neighborFinset ..).mp hcG) (allAdj c hcv).symm
    hbv.symm hca.symm)

/-- The sharper degree count of Ducoffe and Dumitru. If a nonempty finite
graph is edge-minimal at minimum degree three and is a vertex-minimal
counterexample, at least two-thirds of its vertices plus one are cubic. -/
theorem cubic_count_of_minimal_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q) :
    2 * Fintype.card V + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let H := univ.filter fun x => 3 < G.degree x
  let L₂ := L.filter fun x => ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2
  change 2 * Fintype.card V + 3 ≤ 3 * L.card
  have notThree (x : V) : G.degree x ≠ 3 ↔ 3 < G.degree x := by
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  have split : L.card + H.card = Fintype.card V := by
    simpa only [L, H, notThree, card_univ] using
      (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  have hn : 0 < Fintype.card V := by
    by_contra! no
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have zero : G.minDegree = 0 := by simp
    omega
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v⟩ := ‹Nonempty V›
  have positiveDegree : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact zero_lt_three.trans_le (hmin.trans (G.minDegree_le_degree v))
  obtain ⟨w, hw⟩ := card_pos.mp positiveDegree
  have cubic : ∃ u, G.degree u = 3 := by
    rcases edge ((G.mem_neighborFinset ..).mp hw) with h | h
    · exact ⟨v, h⟩
    · exact ⟨w, h⟩
  have htwo := highNeighbors_le_two G nbr
  have no4 : ¬ cycleGraph 4 ⊑ G := noCycle 2 (by decide)
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hx' : G.degree x ≠ 3 := (notThree x).mpr (mem_filter.mp hx).2
        have eqN : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hx', h⟩⟩
        rw [Finset.sum_boole, eqN, G.card_neighborFinset_eq_degree, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        have eqN : H.filter (fun x => G.Adj x y) = ((G.neighborFinset y).filter (fun x => 3 < G.degree x)) := by
          ext x
          simp [H, G.adj_comm, and_comm]
        rw [Finset.sum_boole, eqN, Nat.cast_id]
  have lower : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _x ∈ H, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have upper : ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card ≤ L.card + L₂.card := by
    calc
      _ ≤ ∑ y ∈ L, (1 + if ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro y hy
        have h := htwo y (mem_filter.mp hy).2
        split <;> omega
      _ = _ := by rw [sum_add_distrib, Finset.sum_boole]; simp [L₂]
  obtain ⟨Q, hQ⟩ := exists_high_graph G
  have cardQ : Fintype.card {x : V // 3 < G.degree x} = H.card :=
    Fintype.card_ofFinset (p := {x | 3 < G.degree x}) H (by simp [H])
  by_cases hlarge : 2 ≤ H.card
  · have hEdges : Q.edgeFinset.card ≤ 2 * H.card - 3 :=
      edge_bound_of_low_degree H.card _ Q cardQ hlarge
        (fun W _ K _ sub => high_subgraph_has_low_degree G cubic htwo noCycle smaller Q hQ K sub)
    have hL₂ : L₂.card ≤ Q.edgeFinset.card := two_high_count_le_edges G no4 Q hQ
    omega
  · have hL₂ : L₂.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have a : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2 := (mem_filter.mp hx).2
      have b : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)) ⊆ H := by
        intro w hw
        exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
      have := card_le_card b
      omega
    by_cases hnone : H.card = 0
    · have h := hmin.trans (G.minDegree_le_degree v)
      have hle := card_le_card (subset_univ (G.neighborFinset v))
      rw [card_univ, G.card_neighborFinset_eq_degree] at hle
      omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
      have h := six_le_card_of_high_vertex G hmin no4 x (mem_filter.mp hx).2
      omega

-- The finitary relabeling and critical-graph choice follow the merged R2 reduction.
private theorem same_minimum {W : Type*} (J : SimpleGraph W) (f g : Fintype W)
    (d e : DecidableRel J.Adj) :
    @SimpleGraph.minDegree W J f d = @SimpleGraph.minDegree W J g e := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

private theorem classical_minimum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (h : 3 ≤ G.minDegree) :
    (letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _; 3 ≤ G.minDegree) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  cases hd
  exact h

private theorem numbered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), 3 ≤ H.minDegree ∧
      ¬ ∃ (k : ℕ) (v : Fin (Fintype.card V)) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨H,?_,?_⟩
  · exact classical_minimum H (minimum.trans iso.minDegree_eq.ge)
  · rintro ⟨k,v,c,hk,hc,hl⟩
    exact bad ⟨k,iso v,c.map iso.toHom,hk,hc.map iso.injective,by simpa using hl⟩

private theorem delete_high_edge {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (minimum : 3 ≤ G.minDegree) (adj : G.Adj a b)
    (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a,b)}).minDegree := by
  let H := G.deleteEdges {s(a,b)}
  have : Nonempty (Fin n) := ⟨a⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have changeRow : H.neighborFinset v =
      if v = a then (G.neighborFinset v).erase b else
      if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
    ext z
    split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,mem_erase] <;> grind
  change 3 ≤ (H.neighborFinset v).card
  rw [changeRow]
  split_ifs with va vb
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr adj),card_neighborFinset_eq_degree]
    omega
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr adj.symm),card_neighborFinset_eq_degree]
    omega
  · exact minimum.trans (G.minDegree_le_degree v)

/-- A counterexample yields a graph on `Fin n` of no greater order, chosen by
minimizing order and then edge count. It has the usual local criticality
properties and at least two-thirds of its vertices plus one of degree three. -/
theorem exists_small_counterexample_with_cubic_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ n ≤ Fintype.card V, ∃ H : SimpleGraph (Fin n), 3 ≤ H.minDegree ∧
      (¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∧
      (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (H.induce S).minDegree < 3) ∧
      (∀ ⦃a b⦄, H.Adj a b → H.degree a = 3 ∨ H.degree b = 3) ∧
      (∀ a, ∃ b, H.Adj a b ∧ H.degree b = 3) ∧
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        Fintype.card W < n → 3 ≤ K.minDegree →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K) ∧
      2 * n + 3 ≤ 3 * (univ.filter (fun x => H.degree x = 3)).card := by
  let P {n : ℕ} (H : SimpleGraph (Fin n)) := 3 ≤ H.minDegree ∧
    ¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k
  have someOrder : ∃ n, ∃ H : SimpleGraph (Fin n), P H :=
    ⟨Fintype.card V,numbered G minimum bad⟩
  let n := Nat.find someOrder
  obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph (Fin n), P J := Nat.find_spec someOrder
  have someSize : ∃ m, ∃ H : SimpleGraph (Fin n), P H ∧ H.edgeFinset.card = m :=
    ⟨_,J,hJ,rfl⟩
  obtain ⟨H,⟨hmin,noCycle⟩,edgeCount⟩ := Nat.find_spec someSize
  have proper (S : Set (Fin n)) (_ : S.Nonempty) (hne : S ≠ Set.univ) :
      (H.induce S).minDegree < 3 := by
    by_contra! h
    obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    have less : Fintype.card S < n := by
      simpa using Fintype.card_lt_of_injective_of_notMem (fun y : S => y.val) Subtype.val_injective
        (b := v) (fun ⟨y,eq⟩ => hv (eq ▸ y.property))
    have badS : ¬ ∃ (k : ℕ) (v : S) (c : (H.induce S).Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      let lift : H.induce S →g H := ⟨Subtype.val,fun hh => hh⟩
      exact noCycle ⟨k,u.val,c.map lift,hk,hc.map Subtype.val_injective,by simpa using hl⟩
    exact Nat.find_min someOrder less (numbered (H.induce S) h badS)
  have edge (a b : Fin n) (adj : H.Adj a b) : H.degree a = 3 ∨ H.degree b = 3 := by
    by_contra! h
    have ha := hmin.trans (H.minDegree_le_degree a)
    have hb := hmin.trans (H.minDegree_le_degree b)
    let K := H.deleteEdges {s(a,b)}
    have small : K.edgeFinset.card < Nat.find someSize := by
      have erased : K.edgeFinset = H.edgeFinset.erase s(a,b) := by
        ext e
        simp [K,edgeSet_deleteEdges,and_comm]
      rw [erased,← edgeCount]
      exact card_erase_lt_of_mem (H.mem_edgeFinset.mpr adj)
    have ma : 4 ≤ H.degree a := by omega
    have mb : 4 ≤ H.degree b := by omega
    have minK := classical_minimum K (delete_high_edge H hmin adj ma mb)
    apply Nat.find_min someSize small
    refine ⟨K,⟨minK,?_⟩,?_⟩
    · rintro ⟨k,v,c,hk,hc,hl⟩
      have leH : K ≤ H := H.deleteEdges_le _
      exact noCycle ⟨k,v,c.mapLe leH,hk,hc.mapLe leH,by simpa using hl⟩
    · apply congrArg Finset.card
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
  have nbr (a : Fin n) : ∃ b, H.Adj a b ∧ H.degree b = 3 := by
    let S : Set (Fin n) := {v | v ≠ a}
    have lower := hmin.trans (H.minDegree_le_degree a)
    obtain ⟨b,hb⟩ := (H.degree_pos_iff_exists_adj a).mp (by omega)
    have sn : S.Nonempty := ⟨b,hb.ne.symm⟩
    have : Nonempty S := sn.to_subtype
    have small := proper S sn (by
      intro heq
      have ha : a ∈ S := heq ▸ Set.mem_univ a
      exact ha rfl)
    obtain ⟨v,hv⟩ := (H.induce S).exists_minimal_degree_vertex
    have smallDegree : (H.induce S).degree v < 3 :=
      lt_of_eq_of_lt (hv.symm.trans (same_minimum _ _ _ _ _)) small
    have changed : ((H.induce S).neighborFinset v).map (.subtype (· ∈ S)) =
        (H.neighborFinset v.val).erase a := by
      rw [SimpleGraph.map_neighborFinset_induce]
      ext z
      simp [S,and_comm]
    have count := congrArg Finset.card changed
    rw [card_map,card_neighborFinset_eq_degree] at count
    have general := hmin.trans (H.minDegree_le_degree v.val)
    by_cases ha : a ∈ H.neighborFinset v.val
    · rw [card_erase_of_mem ha,card_neighborFinset_eq_degree] at count
      exact ⟨v.val,((H.mem_neighborFinset v.val a).mp ha).symm,by omega⟩
    · rw [erase_eq_of_notMem ha,card_neighborFinset_eq_degree] at count
      omega

  have noCopy (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ H := by
    intro h
    have hpow : 3 ≤ 2 ^ k :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v, c, hcycle, length⟩ := (cycleGraph_isContained_iff hpow).mp h
    exact noCycle ⟨k, v, c, hk, hcycle, length⟩
  have smaller (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (size : Fintype.card W < Fintype.card (Fin n)) (minimum : 3 ≤ K.minDegree) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K := by
    have size' : Fintype.card W < n := by simpa using size
    by_contra! no
    have badK : ¬ ∃ (k : ℕ) (v : W) (c : K.Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      rintro ⟨k, v, c, hk, hc, hl⟩
      have hpow : 3 ≤ 2 ^ k := hl ▸ hc.three_le_length
      exact (no k hk).false ((cycleGraph_isContained_iff hpow).mpr ⟨v, c, hc, hl⟩).some
    exact Nat.find_min someOrder size' (numbered K minimum badK)
  have count := cubic_count_of_minimal_counterexample H hmin (fun {a b} adj => edge a b adj)
    (fun a _ => nbr a) noCopy smaller
  refine ⟨n, Nat.find_min' someOrder (numbered G minimum bad), H, hmin, noCycle, proper,
    fun {a b} adj => edge a b adj, nbr, ?_, ?_⟩
  · intro W _ K _ size hK
    exact smaller W K (by simpa using size) hK
  · simpa using count

end Erdos64HighVertices

/-
# Parity obstruction for cubic bipartite Erdős–Gyárfás counterexamples

A nonempty set of left vertices with even incidence at each right vertex
yields a once-subdivided cubic multigraph. A parallel pair gives a square.
In the simple case the contraction is a smaller cubic counterexample.
This applies the same length doubling as Ducoffe and Dumitru, arXiv:2609.28594,
Theorem 3.8, preserving cubic regularity.
-/

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v w

open Erdos64HighVertices (cycle_of_ring square_of_four)

/-- Interleave two disjoint injective cyclic vertex sequences to lift a cycle. -/
theorem interleave_cycle {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] (front back : Fin m → V)
    (front_inj : Function.Injective front) (back_inj : Function.Injective back)
    (apart : ∀ i j, front i ≠ back j)
    (first : ∀ i, G.Adj (front i) (back i))
    (second : ∀ i, G.Adj (back i) (front (i + 1))) : cycleGraph (2 * m) ⊑ G := by
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then front idx else back idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := front_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · exact (apart _ _ hab).elim
    · exact (apart _ _ hab.symm).elim
    · have hidx := back_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact first _
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact second _
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact second _
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four
      (inc a r (mem_filter.mp (included r ar)).2)
      (inc b r (mem_filter.mp (included r br)).2).symm
      (inc b t (mem_filter.mp (included t bt)).2)
      (inc a t (mem_filter.mp (included t at')).2).symm
      (fun e => hab (front.injective e)) (fun e => ne (back.injective e)))
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ ∃ r, a.val ∈ pairs r ∧ b.val ∈ pairs r
    symm := ⟨fun _ _ ⟨h, r, ha, hb⟩ => ⟨h.symm, r, hb, ha⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have other (a : S) (r : R) (ar : a.val ∈ pairs r) :
      ∃! b : S, b ≠ a ∧ b.val ∈ pairs r := by
    have cardRest : ((pairs r).erase a.val).card = 1 := by
      rw [card_erase_of_mem ar, pairSize r ⟨a.val, ar⟩]
    obtain ⟨b, hb⟩ := card_eq_one.mp cardRest
    have bmem : b ∈ (pairs r).erase a.val := by rw [hb]; simp
    obtain ⟨bne, br⟩ := mem_erase.mp bmem
    have bS := (mem_filter.mp (included r br)).1
    refine ⟨⟨b, bS⟩, ⟨fun h => bne (congrArg Subtype.val h), br⟩, ?_⟩
    intro c ⟨cne, cr⟩
    have cMem : c.val ∈ (pairs r).erase a.val :=
      mem_erase.mpr ⟨fun h => cne (Subtype.ext h), cr⟩
    exact Subtype.ext (by simpa only [hb, mem_singleton] using cMem)
  have degree (a : S) : Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun r hr => (other a r (mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro r hr
      have spec := (other a r (mem_filter.mp hr).2).choose_spec.1
      exact (Q.mem_neighborFinset ..).mpr ⟨spec.1.symm, r, (mem_filter.mp hr).2, spec.2⟩
    · intro r hr t ht same
      have h1 := (other a r (mem_filter.mp hr).2).choose_spec.1
      have h2 := (other a t (mem_filter.mp ht).2).choose_spec.1
      exact unique_pair (fun h => h1.1 (Subtype.ext h.symm))
        (mem_filter.mp hr).2 h1.2 (mem_filter.mp ht).2 (same ▸ h2.2)
    · intro b hb
      obtain ⟨ne, r, ar, br⟩ := (Q.mem_neighborFinset ..).mp hb
      let hr : r ∈ univ.filter (fun t => a.val ∈ pairs t) := mem_filter.mpr ⟨mem_univ _, ar⟩
      exact ⟨r, hr, (other a r ar).unique (other a r ar).choose_spec.1 ⟨ne.symm, br⟩⟩
  refine ⟨Q, degree, ?_⟩
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : Q.Adj (c i) (c (i + 1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => (step i).2
  have midInj : Function.Injective mid := by
    intro i j e
    have ar : (c i).val ∈ pairs (mid j) := e ▸ hfirst i
    have br : (c (i+1)).val ∈ pairs (mid j) := e ▸ hsecond i
    have contains (x : S) (hx : x.val ∈ pairs (mid j)) :
        x = c i ∨ x = c (i+1) := by
      by_cases eq : x = c i
      · exact Or.inl eq
      · exact Or.inr ((other (c i) (mid j) ar).unique ⟨eq, hx⟩ ⟨(step i).ne.symm, br⟩)
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i + 1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j + 1 = i := c.injective e2
        have twozero : (1 : Fin m) + 1 = 0 := add_left_cancel
          (show i + (1 + 1) = i + 0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have val : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val twozero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
        omega
      · have e3 : j + 1 = i + 1 := c.injective e2
        exact (add_right_cancel e3).symm
  exact interleave_cycle G hm (fun i => front (c i).val) (fun i => back (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (front.injective eq)))
    (fun _ _ eq => midInj (back.injective eq))
    (fun i j => apart (c i).val (mid j))
    (fun i => inc _ _ (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (inc _ _ (mem_filter.mp (included (mid i) (hsecond i))).2).symm)

/-- A nonempty set of at most three elements and even cardinality has cardinality two. -/
theorem card_two_of_even {L : Type*} (S : Finset L) (ne : S.Nonempty) (le : S.card ≤ 3)
    (even : Even S.card) : S.card = 2 := by
  have pos := card_pos.mpr ne
  obtain ⟨d, hd⟩ := even
  omega

/-- A minimum-order cubic counterexample cannot contain a nonempty even
incidence set on one side of a cubic bipartite representation. -/
theorem even_incidence_eq_empty {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card (L ⊕ R) → Nonempty W → (∀ v, Q.degree v = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (S : Finset L) (even : ∀ r, Even ((S.filter (fun l => rel l r)).card)) : S = ∅ := by
  classical
  by_contra! nonemptyS
  let hits (r : R) := S.filter (fun l => rel l r)
  have two (r : R) (h : (hits r).Nonempty) : (hits r).card = 2 := by
    have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (right r).le
    exact card_two_of_even _ h bound (even r)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc (bad 2 (by decide)) S hits (fun _ => Subset.rfl) two
  have degree (a : S) : Q.degree a = 3 := by
    rw [count, ← left a.val]
    congr 1
    ext r
    simp [hits, a.property]
  have size : Fintype.card S < Fintype.card (L ⊕ R) := by
    obtain ⟨u, hu⟩ := nonemptyS
    have oneR : Nonempty R := by
      obtain ⟨r, _⟩ := card_pos.mp (show 0 < (univ.filter (rel u)).card by rw [left]; decide)
      exact ⟨r⟩
    have bound := Fintype.card_le_of_injective (fun x : S => x.val) Subtype.val_injective
    rw [Fintype.card_sum]
    have pos := Fintype.card_pos_iff.mpr oneR
    omega
  obtain ⟨k, hk, c⟩ := smaller S Q size ⟨⟨nonemptyS.choose, nonemptyS.choose_spec⟩⟩ degree
  have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  apply bad (k + 1) (by omega)
  rw [pow_succ, Nat.mul_comm]
  exact lift _ hm c

/-- A singleton odd syndrome contracts to a graph with exactly one degree-two
vertex. The exceptional right vertex loses one incident edge before contraction. -/
theorem contract_singleton_syndrome {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (r₀ : R) (odd : Odd ((S.filter (fun l => rel l r₀)).card))
    (even : ∀ r ≠ r₀, Even ((S.filter (fun l => rel l r)).card)) :
    ∃ (z : S) (Q : SimpleGraph S),
      Q.degree z = 2 ∧ (∀ x, x ≠ z → Q.degree x = 3) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  let hits (r : R) := S.filter (fun l => rel l r)
  have bound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r).le
  have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
    obtain ⟨k, hk⟩ := odd
    change (hits r₀).card = 2 * k + 1 at hk
    have h := bound r₀
    omega
  obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
  let z : S := ⟨w, (mem_filter.mp hw).1⟩
  let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
  have included (r : R) : pairs r ⊆ hits r := by
    by_cases h : r = r₀
    · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
    · simp [pairs, h]
  have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
    by_cases h : r = r₀
    · subst r
      have hp := card_pos.mpr hn
      simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
      have h := oddSize.2
      omega
    · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
      simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc no4 S pairs included pairSize
  have pair_mem (x : S) (r : R) :
      x.val ∈ pairs r ↔ rel x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
    by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
  have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
      (univ.filter (rel w)).erase r₀ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
    simp [z, and_comm]
  refine ⟨z, Q, ?_, ?_, lift⟩
  · rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩), left]
  · intro x hx
    have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
    have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (rel x.val) := by
      ext r
      simp [pair_mem, ne]
    rw [count, counted, left]

end Erdos64Parity

namespace Erdos64Syndrome

open Finset
open scoped symmDiff

variable {L R : Type*}

private theorem filter_symmDiff [DecidableEq L] (p : L → Prop) [DecidablePred p] (S T : Finset L) :
    (S ∆ T).filter p = (S.filter p) ∆ (T.filter p) := by
  ext l
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem card_symmDiff_add_twice_inter [DecidableEq L] (S T : Finset L) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := Finset.card_union_add_card_inter S T
  have hd : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  omega

/-- Symmetric difference on the left gives symmetric difference of the parity syndromes. -/
theorem syndrome_symmDiff [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (S T : Finset L) :
    let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
    syndrome (S ∆ T) = syndrome S ∆ syndrome T := by
  intro syndrome
  ext r
  have h := card_symmDiff_add_twice_inter (S.filter (fun l => a l r)) (T.filter (fun l => a l r))
  simp only [syndrome, mem_filter, mem_univ, true_and, mem_symmDiff, filter_symmDiff, Nat.odd_iff]
  omega

/-- For a finite balanced incidence relation of right degree three, some nonempty proper
selection of left vertices has at most one odd right neighborhood. -/
theorem exists_subset_odd_card_le_one {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]
    (a : L → R → Prop) [DecidableRel a] (hcard : Fintype.card L = Fintype.card R)
    (hright : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) :
    ∃ S : Finset L, S.Nonempty ∧ S ≠ univ ∧
      ((univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))).card ≤ 1 := by
  classical
  let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
  have hzero : syndrome ∅ = ∅ := by simp [syndrome]
  have hall : syndrome univ = univ := by
    have hodd : Odd (3 : ℕ) := by decide
    simp [syndrome, hright, hodd]
  obtain ⟨r⟩ := ‹Nonempty R›
  have hsize : 3 ≤ Fintype.card R := by
    simpa only [hright, card_univ, hcard] using
      (Finset.card_filter_le (univ : Finset L) (fun l => a l r))
  by_cases hinj : Function.Injective (syndrome)
  · have hcards : Fintype.card (Finset L) = Fintype.card (Finset R) := by
      simp only [Fintype.card_finset, hcard]
    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩).2
    obtain ⟨S, hS⟩ := hsurj {r}
    have hScard : (syndrome S).card = 1 := by simp [hS]
    refine ⟨S, Finset.nonempty_iff_ne_empty.mpr ?_, ?_, hScard.le⟩
    · intro hs
      rw [hs, hzero, card_empty] at hScard
      omega
    · intro hs
      rw [hs, hall, card_univ] at hScard
      omega
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp hinj
    have hST : syndrome (S ∆ T) = ∅ := by
      have hadd := syndrome_symmDiff a S T
      change syndrome (S ∆ T) = syndrome S ∆ syndrome T at hadd
      rw [hadd, he, Finset.symmDiff_eq_empty]
    have hSTcard : (syndrome (S ∆ T)).card = 0 := by simp [hST]
    refine ⟨S ∆ T, Finset.symmDiff_nonempty.mpr hne, ?_, hSTcard.le.trans (by decide)⟩
    intro hs
    rw [hs, hall, card_univ] at hSTcard
    omega

end Erdos64Syndrome

/- Join two copies of a cubic graph with one degree-two vertex across a bridge.
The projection of cycles follows the bridge-doubling argument in the merged
Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1 reduction. -/
namespace Erdos64Double
open SimpleGraph Finset

open Classical in
theorem complete_defect {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : G'.degree a=2)
    (other : ∀ v, v ≠ a → G'.degree v=3) :
    ∃ H : SimpleGraph (V ⊕ V), (∀ x, H.degree x=3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ G' := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }

  refine ⟨H, ?_, ?_⟩
  · intro x
    have side (u : V) : H.neighborFinset (Sum.inl u) =
        (G'.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u=a then {Sum.inr a} else ∅) := by
      ext y
      cases y with
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : V) : H.neighborFinset (Sum.inr u) =
        (G'.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u=a then {Sum.inl a} else ∅) := by
      ext y
      cases y with
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    rw [←card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
    | inr u =>
      rw [side']
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
  intro m hm found
  obtain ⟨x,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  apply (cycleGraph_isContained_iff hm).mpr
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)

  have hb : H.IsBridge s(Sum.inl a,Sum.inr a) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := hside w nh
    simp at eq
  have hno_bridge := hb.notMem_edges_of_isCycle hc
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩


end Erdos64Double

namespace Erdos64Bipartition

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem card_filter_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V)
    (p : V → Prop) [DecidablePred p] (h : ∀ w, G.Adj v w → p w) :
    ((univ : Finset {w : V // p w}).filter (fun w => G.Adj v w.val)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro w hw
    exact (G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2
  · intro w hw
    have hw' := (G.mem_neighborFinset v _).mp hw
    exact ⟨⟨w, h w hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩

/-- The two color classes of a finite nonempty cubic bipartite graph have the same size,
and each vertex has exactly three neighbors in the opposite class. -/
theorem exists_cubic_color_classes [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hb : G.IsBipartite) (hc : G.IsRegularOfDegree 3) :
    ∃ C : G.Coloring Bool,
      let L := {v : V // C v = false}
      let R := {v : V // C v ≠ false}
      Nonempty R ∧ Fintype.card L = Fintype.card R ∧ Fintype.card V = 2 * Fintype.card L ∧
      (∀ l : L, ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3) ∧
      (∀ r : R, ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3) := by
  let C : G.Coloring Bool := hb.toColoring (by simp)
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  have hleft (l : L) : ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3 := by
    refine (card_filter_eq_degree l.val (fun w => C w ≠ false) ?_).trans (hc l.val)
    intro w hw he
    exact C.valid hw (l.prop.trans he.symm)
  have hright (r : R) : ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3 := by
    have heq : (univ : Finset L).filter (fun l => G.Adj l.val r.val) =
        univ.filter (fun l => G.Adj r.val l.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact G.adj_comm l.val r.val
    rw [heq]
    refine (card_filter_eq_degree r.val (fun w => C w = false) ?_).trans (hc r.val)
    intro w hw
    by_contra he
    exact C.valid hw ((Bool.eq_true_of_not_eq_false r.prop).trans (Bool.eq_true_of_not_eq_false he).symm)
  have hcard := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (l : L) (r : R) => G.Adj l.val r.val) (s := (univ : Finset L)) (t := (univ : Finset R))
  have hcard' : Fintype.card L * 3 = Fintype.card R * 3 := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, hleft, hright] using hcard
  have heq : Fintype.card L = Fintype.card R := by omega
  have hv : Fintype.card L + Fintype.card R = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun v : V => C v = false))
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have ht : Fintype.card V = 2 * Fintype.card L := by omega
  exact ⟨C, hR, heq, ht, hleft, hright⟩

end Erdos64Bipartition

/- A smallest cubic counterexample to Erdős–Gyárfás cannot be bipartite.
Even incidences contract into a cubic graph on the selected side; a single
odd incidence produces one defect, repaired by a bridge between two copies.
Every cycle in the smaller cubic graph gives a dyadic cycle in the original
when its length is dyadic. -/
namespace Erdos64Descent
open Finset SimpleGraph Erdos64Bipartition Erdos64Parity

open Classical in
theorem bipartite_of_smaller {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 3) (bip : G.IsBipartite)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ v, Q.degree v = 3) →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C, nonemptyR, equalCards, cardVertices, leftDegree, rightDegree⟩ :=
    exists_cubic_color_classes bip regular
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  let a : L → R → Prop := fun l r => G.Adj l.val r.val
  let := nonemptyR
  let front : L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let back : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have apart (l : L) (r : R) : front l ≠ back r := by
    intro eq
    change l.val = r.val at eq
    exact r.property (eq ▸ l.property)
  have inc (l : L) (r : R) : a l r → G.Adj (front l) (back r) := id
  change Fintype.card L = Fintype.card R at equalCards
  change Fintype.card V = 2 * Fintype.card L at cardVertices
  have card : Fintype.card (L ⊕ R) = Fintype.card V := by
    calc
      _ = Fintype.card L + Fintype.card R := Fintype.card_sum
      _ = 2 * Fintype.card L := by rw [← equalCards, two_mul]
      _ = _ := cardVertices.symm
  by_contra bad
  have noDyadic (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ G :=
    fun h => bad ⟨k, hk, h⟩
  obtain ⟨S,positive,proper,atMost⟩ :=
    Erdos64Syndrome.exists_subset_odd_card_le_one a equalCards rightDegree
  let odds := (univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))
  change odds.card ≤ 1 at atMost
  by_cases empty : odds = ∅
  · have allEven (r : R) : Even ((S.filter (fun l => a l r)).card) := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      have mem : r ∈ odds := Finset.mem_filter.mpr ⟨mem_univ r,odd⟩
      simp [empty] at mem
    have e := even_incidence_eq_empty a G front back apart inc leftDegree rightDegree noDyadic
      (fun W _ Q _ h ne regular => smaller W Q (card ▸ h) ne regular) S allEven
    exact positive.ne_empty e
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have rest (z : R) (different : z ≠ r) : Even ((S.filter (fun l => a l z)).card) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    have hz : z ∈ odds := Finset.mem_filter.mpr ⟨mem_univ z,odd⟩
    exact different ((Finset.card_le_one.mp atMost) z hz r hr)
  obtain ⟨z,Q,degree,other,carry⟩ := contract_singleton_syndrome a G front back apart inc leftDegree rightDegree
    (noDyadic 2 (by decide)) S r (Finset.mem_filter.mp hr).2 rest
  obtain ⟨H,reg,lift⟩ := Erdos64Double.complete_defect Q z degree other
  have lessS : S.card < Fintype.card L := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have less : Fintype.card (S ⊕ S) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe, cardVertices]
    omega
  obtain ⟨k,hk,hcycle⟩ := smaller (S ⊕ S) H less ⟨Sum.inl z⟩ reg
  have hk3 : 3 ≤ 2^k := by calc
    3 ≤ 2^2 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have bigger := carry (2^k) hk3 (lift (2^k) hk3 hcycle)
  have poweq : 2^(k+1) = 2*2^k := by ring
  exact noDyadic (k+1) (by omega) (poweq ▸ bigger)

end Erdos64Descent

/-
# Selecting pairs by polynomial parity

Each right vertex carrying a triple has two binary variables. The three
incidences use the values x, y, and x + y. A quadratic polynomial at a left
vertex rules out selected degree one or two. Chevalley–Warning gives a
nonzero assignment when the number of constrained left vertices is
less than the number of right triples.
-/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

/-- Select pairs from the right triples, requiring selected degree zero or at
least three at each member of a strictly smaller constrained left set. -/
theorem exists_even_pairs_on {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ∈ T, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  let forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
    if i = 0 then x else if i = 1 then y else x + y
  let edgeValue (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
    forms (w (e.1, 0)) (w (e.1, 1)) e.2
  let edgePoly (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
    if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)
  let badTest (U : Finset (R × Fin 3)) :
      MvPolynomial (R × Fin 2) (ZMod 2) :=
    (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e
  have edge_degree (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
    dsimp only [edgePoly]
    split_ifs
    · simp
    · simp
    · exact (totalDegree_add _ _).trans (by simp)
  have eval_edge (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
      eval w (edgePoly e) = edgeValue w e := by
    dsimp only [edgePoly, edgeValue, forms]
    split_ifs <;> simp
  have test_degree (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
    classical
    have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le (fun e _ => edge_degree e)
    have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro T hT
      calc
        _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
        _ = 2 := by simp [(mem_powersetCard.mp hT).2]
    exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)
  have eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
    fin_cases x <;> first | contradiction | rfl
  have eval_test (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
      let S := U.filter (fun e => edgeValue w e ≠ 0)
      eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
    classical
    intro S
    simp only [badTest, map_add, map_sum, map_prod, eval_edge]
    congr 1
    · calc
        _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases h : edgeValue w e = 0
          · simp [h]
          · simp [eq_one_of_ne_zero _ h]
        _ = _ := sum_boole _ _
    · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
          (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
        by_cases h : T ⊆ S
        · rw [if_pos h]
          exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
        · rw [if_neg h]
          obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
          have hz : edgeValue w e = 0 := by
            by_contra! hn
            exact notS (mem_filter.mpr ⟨hT he, hn⟩)
          exact prod_eq_zero he hz
      calc
        _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
          apply sum_congr rfl
          intro T hT
          exact prod_indicator T (mem_powersetCard.mp hT).1
        _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
        _ = _ := by
          have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
            ext T
            simp only [mem_filter, mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
          rw [hSet, card_powersetCard]
  have right_support (x y : ZMod 2) :
      ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
        if x = 0 ∧ y = 0 then 0 else 2 := by
    simp only [forms]
    decide +revert
  have degree_zero_or_at_least_three (d : ℕ)
      (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
    by_contra! bad
    have small : d = 1 ∨ d = 2 := by omega
    rcases small with h | h
    · subst d
      exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
    · subst d
      exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval
  have assignment : ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ∈ T,
        eval w (badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
    let test (l : L) := badTest (U l)
    have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
      calc
        _ ≤ ∑ _l ∈ T, (2 : ℕ) := sum_le_sum (fun l _ => test_degree (U l))
        _ < _ := by
          rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
          change T.card * 2 < Fintype.card R * 2
          omega
    have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
    let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
    let zero : Sol := ⟨0, by
      intro l _
      have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
        dsimp only [edgeValue, forms]
        split_ifs <;> simp
      simpa [test, he] using (eval_test (U l) (0 : R × Fin 2 → ZMod 2))⟩
    have many : 1 < Fintype.card Sol := by
      have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
      obtain ⟨k, hk⟩ := even
      simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
      change Nat.card Sol = 2 * k at hk
      omega
    let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
    obtain ⟨s, different⟩ := exists_ne zero
    exact ⟨s.val, fun h => different (Subtype.ext h),
      fun l hl => s.property l hl⟩
  obtain ⟨w, wne, roots⟩ := assignment
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩
    have root : eval w (badTest (U l)) = 0 := roots l hl
    have hEval := eval_test (U l) w
    change eval w (badTest (U l)) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) at hEval
    rw [root, hCard] at hEval
    exact degree_zero_or_at_least_three _ hEval.symm

/-- At equal color-class sizes, at most one left vertex needs exemption. -/
theorem exists_even_pairs_away_from {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a : L) (balance : Fintype.card L ≤ Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  have smaller : ((univ : Finset L).erase a).card < Fintype.card R := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨pairs, nonempty, subset, size, degree⟩ := exists_even_pairs_on triples _ smaller
  exact ⟨pairs, nonempty, subset, size, fun l h => degree l (mem_erase.mpr ⟨h, mem_univ _⟩)⟩

/-- With strictly more right triples, all used left vertices have degree at
least three. -/
theorem exists_even_pairs {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (strict : Fintype.card L < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  obtain ⟨pairs, nonempty, subset, size, degree⟩ :=
    exists_even_pairs_on triples univ (card_univ.trans_lt strict)
  exact ⟨pairs, nonempty, subset, size, fun l => degree l (mem_univ _)⟩

end Erdos64Polynomial

namespace Erdos64BipartiteProjection

open SimpleGraph Finset

universe u

open Classical in
/-- Join two copies across the deficient vertex. The joining edge belongs to no cycle. -/
private theorem double_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ H : SimpleGraph (X ⊕ X), (∀ x, 3 ≤ H.degree x) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  let H : SimpleGraph (X ⊕ X) := {
    Adj := fun x y => match x, y with
      | .inl u, .inl v | .inr u, .inr v => Q.Adj u v
      | .inl u, .inr v | .inr u, .inl v => u = a ∧ v = a
    symm := ⟨by intro x y h; cases x <;> cases y <;> simp_all [Q.adj_comm]⟩
    loopless := ⟨by intro x; cases x <;> exact Q.loopless.irrefl _⟩ }
  refine ⟨H, ?_, ?_⟩
  · have side (u : X) : H.neighborFinset (.inl u) =
        (Q.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u = a then {Sum.inr a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : X) : H.neighborFinset (.inr u) =
        (Q.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u = a then {Sum.inl a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    intro x
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
    | inr u =>
      rw [side']
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
  intro m hm contained
  obtain ⟨start, c, hc, hlen⟩ := (cycleGraph_isContained_iff hm).mp contained
  let bridge : Sym2 (X ⊕ X) := s(Sum.inl a, Sum.inr a)
  have sameSide : ∀ {x y : X ⊕ X} (w : H.Walk x y), bridge ∉ w.edges → x.isLeft = y.isLeft := by
    intro x y w
    induction w with
    | nil => intro _; rfl
    | @cons x y z hxy w ih =>
      intro h
      have h₁ : s(x,y) ≠ bridge := fun e => h (by simp [e])
      have h₂ : bridge ∉ w.edges := fun e => h (by simp [e])
      have hs : x.isLeft = y.isLeft := by
        cases x <;> cases y
        · rfl
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ rfl).elim
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ Sym2.eq_swap).elim
        · rfl
      exact hs.trans (ih h₂)
  have hb : H.IsBridge bridge := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := sameSide w nh
    simp at eq
  have avoided := hb.notMem_edges_of_isCycle hc
  let U : SimpleGraph (X ⊕ X) := Q.sum Q
  have inside (e : Sym2 (X ⊕ X)) (he : e ∈ c.edges) : e ∈ U.edgeSet := by
    have old := c.edges_subset_edgeSet he
    have diff : e ≠ bridge := fun h => avoided (h ▸ he)
    induction e using Sym2.inductionOn with
    | hf x y =>
      cases x <;> cases y
      · exact old
      · obtain ⟨rfl,rfl⟩ := old; exact (diff rfl).elim
      · obtain ⟨rfl,rfl⟩ := old; exact (diff Sym2.eq_swap).elim
      · exact old
  let collapse : X ⊕ X → X := Sum.elim id id
  let fold : U →g Q := ⟨collapse, by
    rintro (x | x) (y | y) h
    · exact h
    · cases h
    · cases h
    · exact h⟩
  let d := (c.transfer U inside).map fold
  have hl : d.length = m := by simpa [d] using hlen
  have hs (x : X ⊕ X) (hx : x ∈ c.support) : start.isLeft = x.isLeft :=
    sameSide (c.takeUntil x hx) (fun e => avoided (c.edges_takeUntil_subset_edges hx e))
  have hn : d.support.tail.Nodup := by
    rw [show d.support = c.support.map collapse by simp [d, fold], ← List.map_tail]
    apply (List.nodup_map_iff_inj_on hc.support_nodup).mpr
    intro x hx y hy he
    have side := (hs x (List.mem_of_mem_tail hx)).symm.trans (hs y (List.mem_of_mem_tail hy))
    cases x <;> cases y <;> simp_all [collapse]
  have hdc : d.IsCycle := by
    have dnil : ¬d.Nil := by
      intro h
      have hz : d.length = 0 := by rw [h.eq_nil]; rfl
      omega
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, hl ▸ hm⟩
    rw [Walk.isPath_def, d.support_tail_of_not_nil dnil]
    exact hn
  exact (cycleGraph_isContained_iff hm).mpr ⟨_, d, hdc, hl⟩

open Classical in
private theorem complete_or_keep {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  by_cases h : 3 ≤ Q.degree a
  · refine ⟨X, inferInstance, Q, ⟨a⟩, ?_, by omega, fun _ _ h => h⟩
    intro x
    by_cases hx : x = a
    · exact hx.symm ▸ h
    · exact other x hx
  · obtain ⟨H, hd, lift⟩ := double_min_defect Q a ha other
    exact ⟨X ⊕ X, inferInstance, H, ⟨Sum.inl a⟩, hd, by rw [Fintype.card_sum]; omega, lift⟩

open Classical in
private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]

open Classical in
private theorem repair_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 0 < Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  by_cases hd : 2 ≤ Q.degree a
  · exact complete_or_keep Q a hd other
  have one : Q.degree a = 1 := by omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let S : Set X := {z | z ≠ a}
  let b : S := ⟨y, adj.ne.symm⟩
  let Q' := Q.induce S
  have bdegree : 2 ≤ Q'.degree b := by
    change 2 ≤ (Q.induce {z | z ≠ a}).degree b
    rw [degree_remove_vertex Q a b, if_pos adj.symm]
    have h := other y adj.ne.symm
    change 2 ≤ Q.degree y - 1
    omega
  have hnormal (w : S) (hw : w ≠ b) : 3 ≤ Q'.degree w := by
    have hnot : ¬Q.Adj w.val a := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {z | z ≠ a}).degree w
    rw [degree_remove_vertex Q a w, if_neg hnot]
    exact other w.val w.prop
  obtain ⟨W, inst, H, ne, h, size, lift⟩ := complete_or_keep Q' b bdegree hnormal
  have bound : Fintype.card S ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨W, inst, H, ne, h, ?_, ?_⟩
  · let := inst
    omega
  · exact fun m hm h => (lift m hm h).trans (SimpleGraph.Embedding.induce S).isContained

open Classical in
/-- Nontrivial pairs of selected incidences contract to a smaller graph of minimum degree
at least three, allowing one selected left degree to be less than three. -/
theorem project_pairs {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (balance : Fintype.card L ≤ Fintype.card R) (three : 3 ≤ Fintype.card L)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W < Fintype.card V ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  have sides : Fintype.card L + Fintype.card R ≤ Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f injective
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  obtain ⟨Q, count, lift⟩ := Erdos64Parity.contract_pairs rel G front back apart
    (fun _ _ h => h) no4 S pairs included pairSize
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have subCard : Fintype.card S ≤ Fintype.card L :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  by_cases ha : a ∈ S
  · let z : S := ⟨a, ha⟩
    have normal (l : S) (h : l ≠ z) : 3 ≤ Q.degree l := other l (fun e => h (Subtype.ext e))
    have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
      have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
        ext l
        exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
      calc
        _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
        _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
        _ = ∑ r : R, (pairs r).card := by
          simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
        _ ≤ ∑ _r : R, 2 := by
          apply sum_le_sum
          intro r _
          by_cases h : (pairs r).Nonempty
          · exact (pairSize r h).le
          · simp [Finset.not_nonempty_iff_eq_empty.mp h]
        _ = _ := by simp [Nat.mul_comm]
    have lower : 3 * (Fintype.card S - 1) + 1 ≤ (∑ l : S, Q.degree l) := by
      have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
        sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
      have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
        sum_erase_add _ _ (mem_univ z)
      have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
        simp [Nat.mul_comm]
      have hz := positive z
      omega
    have less : 2 * Fintype.card S < Fintype.card V := by
      by_cases eq : Fintype.card L = Fintype.card R
      · omega
      · omega
    obtain ⟨W, fin, H, ne, reg, size, project⟩ := repair_min_defect Q z (positive z) normal
    exact ⟨W, fin, H, ne, reg, size.trans_lt less, fun m hm h => lift m hm (project m hm h)⟩
  · have reg (l : S) : 3 ≤ Q.degree l := other l (fun e => ha (e ▸ l.prop))
    exact ⟨S, inferInstance, Q, hS, reg, by omega, lift⟩

end Erdos64BipartiteProjection


namespace Erdos64Cut
open Finset SimpleGraph
open scoped Classical
universe u

/-- A cut with at least as many triple suppliers as endpoints gives an
original square or a smaller graph with minimum degree three. -/
theorem majority_of_smaller {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r) (size : Fintype.card L ≤ Fintype.card R)
    (three : 3 ≤ Fintype.card L) (triples : R → Fin 3 ↪ L)
    (edges : ∀ r i, G.Adj (front (triples r i)) (back r))
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  have nonemptyL : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := nonemptyL
  obtain ⟨pairs, used, within, counts, degrees⟩ :=
    Erdos64Polynomial.exists_even_pairs_away_from triples a size
  have adjacent (r : R) (l : L) (h : l ∈ pairs r) : G.Adj (front l) (back r) := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (within r h)
    exact eq ▸ edges r i
  obtain ⟨W,finW,Q,nonemptyW,minimum,less,lift⟩ :=
    Erdos64BipartiteProjection.project_pairs G front back apart size three a pairs used
      adjacent counts degrees square
  obtain ⟨k,hk,copy⟩ := small W Q less (Q.le_minDegree_of_forall_le_degree 3 minimum)
  have lower : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨k+1,by omega,?_⟩
  rw [pow_succ,Nat.mul_comm (2^k) 2]
  exact lift (2^k) lower copy

/-- The strict cut inequality in any minimum-order counterexample. -/
theorem strict_cut {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) (S : Finset V) (nonempty : S.Nonempty) :
    (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card < S.card := by
  classical
  by_contra! many
  let B := univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)
  change S.card ≤ B.card at many
  have right (r : B) : r.val ∉ S ∧ 3 ≤ (G.neighborFinset r.val ∩ S).card :=
    (mem_filter.mp r.prop).2
  have build (r : B) : ∃ e : Fin 3 ↪ S, ∀ i, G.Adj (e i).val r.val := by
    obtain ⟨T, inside, count⟩ := exists_subset_card_eq (right r).2
    let index := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans count)).symm
    have subset (i : Fin 3) := Finset.mem_inter.mp (inside (index i).prop)
    refine ⟨⟨fun i => ⟨(index i).val,(subset i).2⟩,?_⟩,?_⟩
    · intro i j eq
      exact index.injective (Subtype.ext (congrArg (fun w : S => w.val) eq))
    · intro i
      exact ((G.mem_neighborFinset ..).mp (subset i).1).symm
  choose triples edge using build
  have nonemptyB : B.Nonempty := card_pos.mp ((card_pos.mpr nonempty).trans_le many)
  obtain ⟨v,hv⟩ := nonemptyB
  have order := Fintype.card_le_of_injective _ (triples ⟨v,hv⟩).injective
  apply bad
  exact majority_of_smaller G (Function.Embedding.subtype (fun x => x ∈ S))
    (Function.Embedding.subtype (fun x => x ∈ B))
    (fun l r eq => (right r).1 ((show l.val = r.val from eq) ▸ l.prop))
    (by simpa using many) (by simpa using order)
    triples edge small


end Erdos64Cut

-- Reduction Erdos64.erdos_64.R5 of Erdős Problem 64
-- Credit: @edjez
namespace OMA.R_Erdos64_erdos_64_R5

open SimpleGraph Finset
open scoped Classical

/-- It suffices to consider nonbipartite graphs in the cubic case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, G.degree v = 3) → ¬ G.IsBipartite →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- In the mixed-degree case every proper nonempty induced subgraph has a
vertex of degree below three. The cubic vertices cover every edge, give every
vertex a cubic neighbor, and satisfy the Ducoffe–Dumitru lower bound. Each
nonempty set has fewer outside vertices with three neighbors in it than it
has vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (G.induce S).minDegree < 3) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    2 * n + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ S : Finset (Fin n), S.Nonempty →
      (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card < S.card) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro nonbipartite mixed V G finite dec minimum
  classical
  by_contra bad
  obtain ⟨n, _, H, hmin, absent, induced, edge, neighbor, smaller, count⟩ :=
    Erdos64HighVertices.exists_small_counterexample_with_cubic_bound G minimum bad
  have found : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
    by_cases regular : ∀ v, H.degree v = 3
    · by_cases bip : H.IsBipartite
      · cases isEmpty_or_nonempty (Fin n) with
        | inl empty => simp at hmin
        | inr inhabited =>
          apply Erdos64Descent.bipartite_of_smaller H regular bip
          intro W finiteW Q decQ size inhabitedW cubic
          exact smaller W Q (by simpa using size)
            (Q.le_minDegree_of_forall_le_degree 3 (fun v => (cubic v).ge))
      · exact nonbipartite n H regular bip
    · obtain ⟨v,hv⟩ := Classical.not_forall.mp regular
      have low := hmin.trans (H.minDegree_le_degree v)
      apply mixed n H hmin ⟨v,by omega⟩ induced edge neighbor count
      apply Erdos64Cut.strict_cut H
      · rintro ⟨k,hk,copy⟩
        have length : 3 ≤ 2^k :=
          (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
        obtain ⟨w,c,cycle,size⟩ := (cycleGraph_isContained_iff length).mp copy
        exact absent ⟨k,w,c,hk,cycle,size⟩
      · intro W _ K _ size
        exact smaller W K (by simpa using size)
  obtain ⟨k,hk,found⟩ := found
  have length : 3 ≤ 2^k :=
    (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v,c,cycle,size⟩ := (cycleGraph_isContained_iff length).mp found
  exact absent ⟨k,v,c,hk,cycle,size⟩

end OMA.R_Erdos64_erdos_64_R5
