import OMAStatements.S_mo_26890

-- Reduction mo-26890.R1: verified conditional reduction, not a complete solution.
-- Credit: @LDJAI

namespace TrailOrdering

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A complete graph with some disjoint edges removed can accommodate any ordered
list of distinct vertices as long as one spare vertex is available. -/
theorem spare_vertex_trail (hub : V)
    (uniqueMissing : ∀ x y z : V, x ≠ y → x ≠ z → ¬ G.Adj x y →
      ¬ G.Adj x z → y = z)
    (rest : List V) :
    ∀ a : V, (a :: rest).Nodup → hub ∉ a :: rest →
      ∃ (b : V) (w : G.Walk a b), w.IsTrail ∧ (a :: rest).Sublist w.support ∧
        ∀ x y : V, s(x, y) ∈ w.edges →
          (x ∈ a :: rest ∧ y ∈ a :: rest) ∨
          (x = hub ∧ y ∈ a :: rest ∧
            ∃ z ∈ a :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: rest ∧
            ∃ z ∈ a :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
  classical
  induction rest with
  | nil =>
    intro a _ _
    refine ⟨a, .nil, by simp, by simp, ?_⟩
    simp
  | cons b rest ih =>
    intro a hn hh
    rw [List.nodup_cons] at hn
    have hat : a ∉ b :: rest := hn.1
    have hhb : hub ∉ b :: rest := fun h => hh (List.mem_cons_of_mem _ h)
    have hab : a ≠ b := by
      intro h
      subst a
      exact hat (by simp)
    have hah : a ≠ hub := by
      intro h
      subst a
      exact hh (by simp)
    have hbh : b ≠ hub := by
      intro h
      subst b
      exact hhb (by simp)
    obtain ⟨c, w, hw, hs, he⟩ := ih b hn.2 hhb
    have hloc : ∀ x y : V, s(x,y) ∈ w.edges →
          (x ∈ a :: b :: rest ∧ y ∈ a :: b :: rest) ∨
          (x = hub ∧ y ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
      intro x y h
      rcases he x y h with h | h | h
      · exact Or.inl ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
      · obtain ⟨rfl, hy, z, hz, hyz, hnadj⟩ := h
        exact Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ hy, z,
          List.mem_cons_of_mem _ hz, hyz, hnadj⟩)
      · obtain ⟨rfl, hx, z, hz, hxz, hnadj⟩ := h
        exact Or.inr (Or.inr ⟨rfl, List.mem_cons_of_mem _ hx, z,
          List.mem_cons_of_mem _ hz, hxz, hnadj⟩)
    have haedge : ∀ y : V, s(a,y) ∉ w.edges := by
      intro y h
      rcases he a y h with h | h | h
      · exact hat h.1
      · exact hah h.1
      · exact hat h.2.1
    by_cases h : G.Adj a b
    · refine ⟨c, .cons h w, hw.cons h (haedge b), ?_, ?_⟩
      · exact hs.cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inl ⟨by simp, by simp⟩
        · exact hloc x y hxy
    · have h1 : G.Adj a hub := by
        by_contra hh'
        exact hbh (uniqueMissing a b hub hab hah h hh')
      have h2 : G.Adj hub b := by
        by_contra hh'
        exact hah (uniqueMissing b a hub hab.symm hbh
          (fun hb => h hb.symm) (fun hb => hh' hb.symm))
      have hhbe : s(hub,b) ∉ w.edges := by
        intro hhbe
        rcases he hub b hhbe with h' | h' | h'
        · exact hhb h'.1
        · obtain ⟨_, _, z, hz, hbz, hbn⟩ := h'
          have haz : a = z := uniqueMissing b a z hab.symm hbz
            (fun hb => h hb.symm) hbn
          exact hat (haz.symm ▸ hz)
        · exact hbh h'.1
      have hahe : s(a,hub) ∉ (Walk.cons h2 w).edges := by
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, haedge hub⟩
        simp [hab, hah]
      refine ⟨c, .cons h1 (.cons h2 w), (hw.cons h2 hhbe).cons h1 hahe, ?_, ?_⟩
      · exact (hs.cons hub).cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, by simp, b, by simp, hab, h⟩)
          · exact Or.inr (Or.inl ⟨rfl, by simp, b, by simp, hab, h⟩)
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
          · exact Or.inr (Or.inr ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
        · exact hloc x y hxy


/-- The exact conjecture holds when the graph has at most one more vertex than
the number of requested terminals. -/
theorem small_order (k n : ℕ) (hk : 0 < k) (hn : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k)
    (terminals : Fin (k + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (walk : G.Walk a b), walk.IsTrail ∧
      (List.ofFn (fun i : Fin (k + 1) => terminals i)).Sublist walk.support := by
  classical
  have hnk : k + 1 ≤ n := by
    simpa using Fintype.card_le_of_injective terminals terminals.injective
  let L := List.ofFn (fun i : Fin (k + 1) => terminals i)
  have hL : L.Nodup := List.nodup_ofFn.mpr terminals.injective
  have hlen : L.length = k + 1 := by simp [L]
  have hne : L ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hd (x : Fin n) : k ≤ G.degree x := by
    let z : Fin (k + 1) := ⟨0, by omega⟩
    let o : Fin (k + 1) := ⟨1, by omega⟩
    have hzo : z ≠ o := by
      intro h
      have := congrArg Fin.val h
      simp [z, o] at this
    by_cases hx : x = terminals z
    · apply (hc x (terminals o)).le_degree
      intro he
      exact hzo (terminals.injective (hx.symm.trans he))
    · exact (hc x (terminals z)).le_degree hx
  have hcompl (x : Fin n) : Gᶜ.degree x ≤ 1 := by
    rw [G.degree_compl]
    simp only [Fintype.card_fin]
    have := hd x
    omega
  have huniq (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyn : ¬G.Adj x y) (hzn : ¬G.Adj x z) : y = z := by
    apply Finset.card_le_one.mp (hcompl x) y ?_ z ?_
    · exact ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hyn⟩)
    · exact ((Gᶜ).mem_neighborFinset x z).mpr ((G.compl_adj x z).mpr ⟨hxz, hzn⟩)
  by_cases hsame : n = k + 1
  · have hfull (x y : Fin n) (hxy : x ≠ y) : G.Adj x y := by
      by_contra hnadj
      have hzero : Gᶜ.degree x = 0 := by
        rw [G.degree_compl]
        simp only [Fintype.card_fin]
        have := hd x
        omega
      have hm : y ∈ Gᶜ.neighborFinset x :=
        ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hnadj⟩)
      have hh : (Gᶜ.neighborFinset x).card = 0 := hzero
      rw [Finset.card_eq_zero.mp hh] at hm
      exact Finset.notMem_empty y hm
    have hchain : L.IsChain G.Adj :=
      (hL.imp (fun h => hfull _ _ h)).isChain
    let w := Walk.ofSupport L hne hchain
    have hw : w.support = L := Walk.support_ofSupport hne hchain
    refine ⟨_, _, w, ?_, ?_⟩
    · apply Walk.IsPath.isTrail
      rw [Walk.isPath_def, hw]
      exact hL
    · change L.Sublist w.support
      rw [hw]
  · have hcard : L.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
      rw [List.toFinset_card_of_nodup hL, hlen, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨hub, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hh' : hub ∉ L := by simpa using hh
    cases hlist : L with
    | nil => exact False.elim (hne hlist)
    | cons a rest =>
      obtain ⟨b, w, hw, hs, _⟩ :=
        spare_vertex_trail G hub huniq rest a (hlist ▸ hL) (hlist ▸ hh')
      refine ⟨a, b, w, hw, ?_⟩
      change L.Sublist w.support
      rw [hlist]
      exact hs


/-- Trim a trail at the first requested terminal without losing the ordered list. -/
theorem trim_start {u v : V} (p : G.Walk u v) (a : V) (rest : List V) :
    p.IsTrail → (a :: rest).Sublist p.support →
      ∃ q : G.Walk a v, q.IsTrail ∧ (a :: rest).Sublist q.support := by
  induction p with
  | nil =>
    intro ht hs
    have ha := hs.subset (by simp : a ∈ a :: rest)
    simp at ha
    subst a
    exact ⟨.nil, ht, hs⟩
  | @cons u v w h p ih =>
    intro ht hs
    by_cases hu : a = u
    · subst a
      exact ⟨.cons h p, ht, hs⟩
    · rw [Walk.support_cons, List.cons_sublist_cons'] at hs
      rcases hs with hs | ⟨hh, _⟩
      · exact ih ht.of_cons hs
      · exact False.elim (hu hh)

/-- A successful routing of the suffix avoiding its initial edge can be
extended by that edge. -/
theorem prepend_edge (a b : V) (rest : List V) (hab : G.Adj a b)
    (h : ∃ (u v : V) (p : (G.deleteEdges {s(a,b)}).Walk u v),
      p.IsTrail ∧ (b :: rest).Sublist p.support) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      (a :: b :: rest).Sublist p.support := by
  classical
  obtain ⟨u, v, p, ht, hs⟩ := h
  let H := G.deleteEdges {s(a,b)}
  obtain ⟨q, hq, hqs⟩ := trim_start H p b rest ht hs
  let r := q.mapLe (G.deleteEdges_le {s(a,b)})
  have hr : r.IsTrail := hq.mapLe _
  have hre : s(a,b) ∉ r.edges := by
    intro hm
    have hm' : s(a,b) ∈ q.edges := by
      simpa [r, Walk.edges_mapLe_eq_edges] using hm
    have he := q.edges_subset_edgeSet hm'
    change s(a,b) ∈ (G.deleteEdges {s(a,b)}).edgeSet at he
    simp [edgeSet_deleteEdges] at he
  refine ⟨a, v, .cons hab r, hr.cons hab hre, ?_⟩
  simp only [Walk.support_cons, List.cons_sublist_cons]
  simpa [r, Walk.support_mapLe_eq_support] using hqs

/-- If the conjecture holds at k, it holds at k+1 for sequences whose first
requested transition is an edge. In particular the known even case reduces
the odd case to nonadjacent end pairs. -/
theorem successor_front (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n) (hadj : G.Adj (t 0) (t (Fin.succ 0))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  let t' : Fin (k + 1) ↪ Fin n :=
    ⟨fun i => t i.succ, fun _ _ h => Fin.succ_injective _ (t.injective h)⟩
  have hc' : (G.deleteEdges {s(t 0,t (Fin.succ 0))}).IsEdgeConnected k :=
    (SimpleGraph.isEdgeConnected_add_one (G := G) (Nat.ne_of_gt hk)).mp hc _
  obtain ⟨u, v, q, hq, hqs⟩ := H _ hc' t'
  rw [List.ofFn_succ] at hqs
  rw [List.ofFn_succ, List.ofFn_succ]
  exact prepend_edge G (t 0) (t (Fin.succ 0))
    (List.ofFn (fun i : Fin k => t i.succ.succ)) hadj ⟨u, v, q, hq, hqs⟩


/-- The first and last vertices of a nonclosed walk occur in that order. -/
theorem endpoints_sublist {a b : V} (p : G.Walk a b) (hne : a ≠ b) :
    [a,b].Sublist p.support := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons h q =>
    exact (List.singleton_sublist.mpr q.end_mem_support).cons_cons _

theorem base_one (n : ℕ) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected 1)
    (t : Fin (1 + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  have hne : t 0 ≠ t (Fin.succ 0) := by
    intro he
    have h := t.injective he
    exact (by decide : (0 : Fin 2) ≠ Fin.succ 0) h
  obtain ⟨p,hp⟩ := ((hc (t 0) (t (Fin.succ 0))).reachable (by decide)).exists_isPath
  refine ⟨_, _, p, hp.isTrail, ?_⟩
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact endpoints_sublist G p hne

/-- Reversing an indexed vertex sequence reverses its list representation. -/
theorem ofFn_rev {m : ℕ} (t : Fin m → V) :
    List.ofFn (fun i => t i.rev) = (List.ofFn t).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

/-- The last-edge variant follows by reversing the terminal order and trail. -/
theorem successor_back (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n)
    (hadj : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  let tr : Fin (k + 2) ↪ Fin n :=
    ⟨fun i => t i.rev, fun _ _ h => Fin.rev_injective (t.injective h)⟩
  obtain ⟨a,b,p,hp,hs⟩ := successor_front k n hk H G hc tr hadj
  refine ⟨b,a,p.reverse,hp.reverse p,?_⟩
  have hrev : List.ofFn (fun i => tr i) = (List.ofFn (fun i => t i)).reverse :=
    ofFn_rev (fun i => t i)
  rw [hrev] at hs
  rw [Walk.support_reverse]
  simpa using hs.reverse

end TrailOrdering


namespace OMA.R_mo_26890_R1

open SimpleGraph

/-- Known even case, restricted to graph orders not covered by small_order. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 0 < k → k % 2 = 0 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support

/-- Known k=3 case; only nonadjacent end pairs on larger graphs remain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 3 →
      ∀ t : Fin 4 ↪ Fin n,
        ¬ G.Adj (t 0) (t (Fin.succ 0)) →
        ¬ G.Adj (t ((0 : Fin 4).rev)) (t ((Fin.succ 0).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

/-- Known k=5 case; only nonadjacent end pairs on larger graphs remain. -/
def H3 : Prop :=
  ∀ (n : ℕ), 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 5 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t (Fin.succ 0)) →
        ¬ G.Adj (t ((0 : Fin 6).rev)) (t ((Fin.succ 0).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

/-- Genuinely open odd k >= 7 case, narrowed by the proved lemmas. -/
def H4 : Prop :=
  ∀ (k n : ℕ), (hk : 7 ≤ k) → k % 2 = 1 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ¬ G.Adj (t 0) (t ⟨1, by omega⟩) →
        ¬ G.Adj (t ((0 : Fin (k+1)).rev)) (t ((⟨1, by omega⟩ : Fin (k+1)).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_26890.main := by
  intro h1 h2 h3 h4 k n hk G hc t
  by_cases hn : n ≤ k+2
  · exact TrailOrdering.small_order k n hk hn G hc t
  by_cases heven : k % 2 = 0
  · exact h1 k n hk heven (by omega) G hc t
  cases k with
  | zero => omega
  | succ k =>
    by_cases hz : k = 0
    · subst k
      exact TrailOrdering.base_one n G hc t
    have hprev : ∀ F : SimpleGraph (Fin n), F.IsEdgeConnected k →
      ∀ u : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : F.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => u i)).Sublist p.support := by
      intro F hf u
      exact h1 k n (by omega) (by omega) (by omega) F hf u
    by_cases hf : G.Adj (t 0) (t (Fin.succ 0))
    · exact TrailOrdering.successor_front k n (by omega) hprev G hc t hf
    by_cases hb : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))
    · exact TrailOrdering.successor_back k n (by omega) hprev G hc t hb
    by_cases hthree : k = 2
    · subst k
      exact h2 n (by omega) G hc t hf hb
    by_cases hfive : k = 4
    · subst k
      exact h3 n (by omega) G hc t hf hb
    exact h4 (k+1) n (by omega) (by omega) (by omega) G hc t hf hb

end OMA.R_mo_26890_R1

