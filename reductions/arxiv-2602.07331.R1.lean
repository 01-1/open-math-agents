import OMAStatements.S_arxiv_2602_07331

/-!
Gorsky and Kuske, Conjectures 1.4 and 1.5, arXiv:2602.07331.

H1 describes four-vertex separators in a cycle-conformal brace of minimum
degree five. H2 is the wheel classification of Aboulker, Theorem 4.3 and
the observation following its proof in "Excluding 4-wheels", arXiv:1202.3549.
H3 retains degrees two and three and the regular cases of degree at least six
with a separator of size between five and d-1. H4 treats the irregular cases.
The four-connectivity argument uses the two-unit Hall surplus of Brualdi
and Perfect, derived here from the brace matching-extension property.
-/
open SimpleGraph OMA.S_arxiv_2602_07331

namespace OMA.R_arxiv_2602_07331_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    (∀ v, 5 ≤ (G.neighborSet v).ncard) →
    ∀ A B : Set (Fin n), G.IsBipartiteWith A B → ∀ W : Finset (Fin n), W.card = 4 →
      ¬(G.induce {v | v ∉ W}).Connected →
      ((↑W : Set (Fin n)) ⊆ A ∨ (↑W : Set (Fin n)) ⊆ B) ∧
        ¬∃ d : ℕ, 2 ≤ d ∧ ∀ v, (G.neighborSet v).ncard = d

def H2 : Prop :=
  ∀ n d : ℕ, 4 ≤ d → d < n → ∀ G : SimpleGraph (Fin n),
    (∀ W : Finset (Fin n), W.card < d → (G.induce {v | v ∉ W}).Connected) →
    (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → ∀ z ∉ p.support,
      {u | G.Adj z u ∧ u ∈ p.support}.ncard < d) →
    IsCompleteBipartite G d d

def H3 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    ∀ d : ℕ, 2 ≤ d → (∀ v, (G.neighborSet v).ncard = d) →
      (d = 2 ∨ d = 3 ∨ (6 ≤ d ∧ ∃ W : Finset (Fin n), 5 ≤ W.card ∧ W.card < d ∧
        ¬(G.induce {v | v ∉ W}).Connected)) → IsCompleteBipartite G d d

def H4 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    (¬∃ d : ℕ, 2 ≤ d ∧ ∀ v, (G.neighborSet v).ncard = d) →
    ((∀ v, 4 ≤ (G.neighborSet v).ncard) → ∀ W : Finset (Fin n), W.card ≤ 3 →
      (G.induce {v | v ∉ W}).Connected) →
    ((∀ v, 5 ≤ (G.neighborSet v).ncard) →
      ∀ A B : Set (Fin n), G.IsBipartiteWith A B → ∀ W : Finset (Fin n), W.card = 4 →
      ¬(G.induce {v | v ∉ W}).Connected →
      (↑W : Set (Fin n)) ⊆ A ∨ (↑W : Set (Fin n)) ⊆ B) →
    ∃ a b : ℕ, IsCompleteBipartite G a b

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem canonical_four_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (minimum : ∀ v, 4 ≤ (G.neighborSet v).ncard) :
    ∀ W : Finset (Fin n), W.card ≤ 3 → (G.induce {v | v ∉ W}).Connected := by
  classical
  let neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

  have mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

  have disjoint_boundary {V : Type} {G : SimpleGraph V} (S : Set V) (v₀ : V)
      (hc : ∀ z : V, (G.induce {w | w ≠ z}).Connected)
      (hin : ∀ z : V, ∃ x ∈ S, x ≠ z) (hout : ∀ z : V, ∃ y ∉ S, y ≠ z) :
      ∃ u ∈ S, ∃ v ∉ S, ∃ a ∈ S, ∃ b ∉ S,
        u ≠ a ∧ v ≠ b ∧ G.Adj u v ∧ G.Adj a b := by
    have cross (z : V) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ u ≠ z ∧ v ≠ z := by
      obtain ⟨x,hx,hxz⟩ := hin z
      obtain ⟨y,hy,hyz⟩ := hout z
      obtain ⟨p⟩ := (hc z).preconnected (⟨x,hxz⟩ : {w : V // w ≠ z}) ⟨y,hyz⟩
      obtain ⟨d,_,hf,ht⟩ := p.exists_boundary_dart (Subtype.val ⁻¹' S) hx hy
      exact ⟨d.fst.val,hf,d.snd.val,ht,d.adj,d.fst.property,d.snd.property⟩
    obtain ⟨u,hu,v,hv,huv,_,_⟩ := cross v₀
    obtain ⟨a,ha,b,hb,hab,hau,_⟩ := cross u
    by_cases hvb : v = b
    · subst b
      obtain ⟨r,hr,s,hs,hrs,_,hsv⟩ := cross v
      by_cases hur : u = r
      · subst r
        exact ⟨a,ha,v,hv,u,hu,s,hs,hau,hsv.symm,hab,hrs⟩
      · exact ⟨u,hu,v,hv,r,hr,s,hs,hur,hsv.symm,huv,hrs⟩
    · exact ⟨u,hu,v,hv,a,ha,b,hb,hau.symm,hvb,huv,hab⟩

  have extend_two {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    classical
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hdis : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    have hm := (Subgraph.IsMatching.subgraphOfAdj h).sup
        (Subgraph.IsMatching.subgraphOfAdj k)
        (hdis.mono M.support_subset_verts N.support_subset_verts)
    have hcard : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using
        (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,hsub⟩ := hG.2.2.2.2 (M ⊔ N) hm hcard
    exact ⟨P,hP,hsub.2 (Or.inl (subgraphOfAdj_adj_self h)),
      hsub.2 (Or.inr (subgraphOfAdj_adj_self k))⟩

  have surplus_of_matching {V : Type} [Fintype V] {G : SimpleGraph V}
      {P : G.Subgraph} (hP : P.IsPerfectMatching) (X : Finset V)
      {a b r s : V} (ha : a ∉ X) (hb : b ∉ X) (hne : a ≠ b)
      (har : P.Adj a r) (hbs : P.Adj b s)
      (hr : r ∈ neighbors G X) (hs : s ∈ neighbors G X) :
      X.card + 2 ≤ (neighbors G X).card := by
    classical
    let f (v : V) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have hf (v : V) : P.Adj v (f v) :=
      Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have finj : Function.Injective f := by
      intro u v huv
      exact hP.1.eq_of_adj_right (huv ▸ hf u) (hf v)
    have hmaps : Set.MapsTo f (↑(insert a (insert b X)) : Set V) (↑(neighbors G X)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hX
      · exact hP.1.eq_of_adj_left (hf _) har ▸ hr
      · exact hP.1.eq_of_adj_left (hf _) hbs ▸ hs
      · exact mem_neighbors.mpr ⟨z,hX,P.adj_sub (hf z)⟩
    have hc := Finset.card_le_card_of_injOn f hmaps finj.injOn
    simp [Finset.card_insert_of_notMem,hne,ha,hb] at hc
    omega

  have brace_hall_surplus {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {X : Finset (Fin n)} (hX : X.Nonempty) (hXA : X ⊆ A)
      (hsize : X.card + 2 ≤ A.card) : X.card + 2 ≤ (neighbors G X).card := by
    classical
    obtain ⟨x,hx⟩ := hX
    have hn : 4 ≤ n := hG.1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hxy⟩ := hG.2.2.1.preconnected.exists_adj_of_nontrivial x
    let T := neighbors G X
    let U := (↑(X ∪ T) : Set (Fin n))
    have hTy {z} (hz : z ∈ T) : z ∈ B := by
      obtain ⟨q,hq,hqz⟩ := mem_neighbors.mp hz
      exact hAB.mem_of_mem_adj (hXA hq) hqz
    have hy : y ∈ T := mem_neighbors.mpr ⟨x,hx,hxy⟩
    have hU {z} : z ∈ U ↔ z ∈ X ∨ z ∈ T := Finset.mem_union
    have hin (z : Fin n) : ∃ v ∈ U, v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y,hU.mpr (.inr hy),hxz ▸ hxy.ne.symm⟩
      · exact ⟨x,hU.mpr (.inl hx),hxz⟩
    have hout (z : Fin n) : ∃ v ∉ U, v ≠ z := by
      have hc := Finset.card_sdiff_add_card_eq_card hXA
      obtain ⟨v,hv,hvz⟩ := Finset.exists_mem_ne (s:= A \ X) (by omega) z
      obtain ⟨hvA,hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨v, fun h => (hU.mp h).elim hvX (fun ht => Set.disjoint_left.mp hAB.disjoint hvA (hTy ht)), hvz⟩
    obtain ⟨u,hu,v,hv,a,ha,b,hb,hua,hvb,huv,hab⟩ :=
      disjoint_boundary U x hG.2.2.2.1 hin hout
    have hit {i j} (hi : i ∈ U) (hj : j ∉ U) (hij : G.Adj i j) : i ∈ T := by
      rcases hU.mp hi with h | h
      · exact (hj (hU.mpr (.inr (mem_neighbors.mpr ⟨i,h,hij⟩)))).elim
      · exact h
    obtain ⟨P,hP,huv',hab'⟩ := extend_two hG huv hab hua (fun he => hb (he ▸ hu))
      (fun he => hv (he ▸ ha)) hvb
    exact surplus_of_matching hP X (fun h => hv (hU.mpr (.inl h)))
      (fun h => hb (hU.mpr (.inl h))) hvb huv'.symm hab'.symm
      (hit hu hv huv) (hit ha hb hab)

  have cut_shore_internal_edge {V : Type} [Fintype V] {G : SimpleGraph V} {C D W : Finset V} (hc : C.Nonempty)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, W.card < (G.neighborSet u).ncard) :
      ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
    classical
    obtain ⟨u,hu⟩ := hc
    by_contra! hno
    have sub : (G.neighborSet u).toFinset ⊆ W := by
      intro v hv
      have hadj : G.Adj u v := Set.mem_toFinset.mp hv
      rcases hcover v with hc | hd | hw
      · exact (hno u hu v hc hadj).elim
      · exact (hsep u hu v hd hadj).elim
      · exact hw
    have h := Finset.card_le_card sub
    have hd := hdeg u
    rw [Set.ncard_eq_toFinset_card'] at hd
    omega

  have brace_shore {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {C D W : Finset (Fin n)} (_hCD : Disjoint C D)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hC : (A ∩ C).Nonempty) (hD : (B ∩ D).Nonempty)
      (hdeg : ∀ u, 2 ≤ (G.neighborSet u).ncard) :
      (A ∩ C).card + 2 ≤ (B ∩ C).card + (B ∩ W).card := by
    classical
    obtain ⟨z,hz⟩ := hD
    obtain ⟨hzB,hzD⟩ := Finset.mem_inter.mp hz
    have hnsub : (G.neighborSet z).toFinset ⊆ A \ (A ∩ C) := by
      intro v hv
      have hadj : G.Adj z v := Set.mem_toFinset.mp hv
      refine Finset.mem_sdiff.mpr ⟨hAB.symm.mem_of_mem_adj hzB hadj, ?_⟩
      intro hv'
      exact hsep _ (Finset.mem_inter.mp hv').2 _ hzD hadj.symm
    have hle := Finset.card_le_card hnsub
    have hdz := hdeg z
    rw [Set.ncard_eq_toFinset_card'] at hdz
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁:=A) (s₂:=C))
    have hall := brace_hall_surplus hG hAB hC Finset.inter_subset_left (by omega)
    have hneighbors : neighbors G (A ∩ C) ⊆ (B ∩ C) ∪ (B ∩ W) := by
      intro v hv
      obtain ⟨u,hu,hadj⟩ := mem_neighbors.mp hv
      obtain ⟨huA,huC⟩ := Finset.mem_inter.mp hu
      have hvB := hAB.mem_of_mem_adj huA hadj
      rcases hcover v with hc | hd | hw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvB,hc⟩)
      · exact (hsep u huC v hd hadj).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvB,hw⟩)
    exact hall.trans ((Finset.card_le_card hneighbors).trans (Finset.card_union_le _ _))

  have brace_cut_size {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {C D W : Finset (Fin n)} (hc : C.Nonempty) (hd : D.Nonempty)
      (hCD : Disjoint C D) (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) : 4 ≤ W.card := by
    classical
    by_contra! hw
    have hmargin u := lt_of_lt_of_le hw (hdeg u)
    obtain ⟨s,t,h⟩ := hG.2.1.exists_isBipartiteWith
    let A := s.toFinset
    let B := t.toFinset
    have hAB : G.IsBipartiteWith A B := by simpa [A,B] using h
    obtain ⟨u,hu,v,hv,huv⟩ := cut_shore_internal_edge hc hcover hsep hmargin
    obtain ⟨r,hr,z,hz,hrz⟩ := cut_shore_internal_edge hd (C:=D) (D:=C) (W:=W)
      (fun i => by rcases hcover i with hc|hd|hw <;> tauto)
      (fun x hx y hy hadj => hsep y hy x hx hadj.symm) hmargin
    have colors {E : Finset (Fin n)} {i j : Fin n} (hi : i ∈ E) (hj : j ∈ E)
        (he : G.Adj i j) : (A ∩ E).Nonempty ∧ (B ∩ E).Nonempty := by
      rcases hAB.mem_of_adj he with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hi⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hj⟩⟩⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hj⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hi⟩⟩⟩
    obtain ⟨ca,cb⟩ := colors hu hv huv
    obtain ⟨da,db⟩ := colors hr hz hrz
    have hm i : 2 ≤ (G.neighborSet i).ncard := by have := hdeg i; omega
    have h1 := brace_shore hG hAB hCD hcover hsep ca db hm
    have h2 := brace_shore hG hAB.symm hCD hcover hsep cb da hm
    have dis : Disjoint (A ∩ W) (B ∩ W) := by
      apply Finset.disjoint_left.mpr
      intro i ha hb
      exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have sub : (A ∩ W) ∪ (B ∩ W) ⊆ W :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at hle
    omega

  have brace_connected_delete_three {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) (W : Finset (Fin n)) (hW : W.card ≤ 3) :
      (G.induce {u | u ∉ W}).Connected := by
    classical
    let H := G.induce {u | u ∉ W}
    have hn : 4 ≤ n := hG.1
    have hlt : W.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨v,hv⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨v,(Finset.mem_sdiff.mp hv).2⟩⟩⟩
    intro a b
    change H.Reachable a b
    by_contra hab
    let C := Finset.univ.filter (fun u => ∃ h : u ∉ W, H.Reachable a ⟨u,h⟩)
    let D := Finset.univ.filter (fun u => u ∉ W ∧ u ∉ C)
    have memC {u} : u ∈ C ↔ ∃ h : u ∉ W, H.Reachable a ⟨u,h⟩ := by simp [C]
    have memD {u} : u ∈ D ↔ u ∉ W ∧ u ∉ C := by simp [D]
    have hc : C.Nonempty := ⟨a.val,memC.mpr ⟨a.property,Reachable.refl _⟩⟩
    have hd : D.Nonempty := ⟨b.val,memD.mpr ⟨b.property,fun hb =>
      (memC.mp hb).elim (fun _ hr => hab hr)⟩⟩
    have hdis : Disjoint C D := Finset.disjoint_left.mpr (fun _ hc hd => (memD.mp hd).2 hc)
    have hcover (z : Fin n) : z ∈ C ∨ z ∈ D ∨ z ∈ W := by
      by_cases h₁ : z ∈ W
      · exact .inr (.inr h₁)
      by_cases h₂ : z ∈ C
      · exact .inl h₂
      exact .inr (.inl (memD.mpr ⟨h₁,h₂⟩))
    have hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v := by
      intro u hu v hv he
      obtain ⟨huw,hru⟩ := memC.mp hu
      obtain ⟨hvw,hvc⟩ := memD.mp hv
      have e : H.Adj ⟨u,huw⟩ ⟨v,hvw⟩ := he
      exact hvc (memC.mpr ⟨hvw,hru.trans e.reachable⟩)
    have := brace_cut_size hG hc hd hdis hcover hsep hdeg
    omega

  exact brace_connected_delete_three hG minimum

private theorem wheel_free_regular {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (conf : IsCycleConformal G) (reg : ∀ v, (G.neighborSet v).ncard = d)
    (v : Fin n) (p : G.Walk v v) (hp : p.IsCycle) (z : Fin n) (hz : z ∉ p.support) :
    {u | G.Adj z u ∧ u ∈ p.support}.ncard < d := by
  classical
  obtain ⟨M,perfect⟩ := conf.2 v p hp ((two_colorable_iff_forall_loop_even.mp hG.2.1) v p)
  obtain ⟨u,edge⟩ := (Subgraph.isPerfectMatching_iff.mp perfect ⟨z,hz⟩).exists
  have adj : G.Adj z u.val := M.adj_sub edge
  have strict : {t | G.Adj z t ∧ t ∈ p.support} ⊂ G.neighborSet z := by
    refine ⟨fun _ h => h.1,?_⟩
    intro h
    exact u.property (h adj).2
  simpa [reg] using Set.ncard_lt_ncard strict

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2602_07331.main := by
  classical
  intro separators wheels regularResidual irregularResidual
  have regular (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsBrace G) (conf : IsCycleConformal G)
      (d : ℕ) (hd : 2 ≤ d) (reg : ∀ v, (G.neighborSet v).ncard = d) :
      IsCompleteBipartite G d d := by
    by_cases four : 4 ≤ d
    · have order : d < n := by
        let v : Fin n := ⟨0,by have := hG.1; omega⟩
        have strict : G.neighborSet v ⊂ Set.univ := by
          apply Set.ssubset_univ_iff_nonempty_compl.mpr
          exact ⟨v,G.irrefl⟩
        simpa [reg] using Set.ncard_lt_ncard strict
      by_cases connected : ∀ W : Finset (Fin n), W.card < d → (G.induce {v | v ∉ W}).Connected
      · exact wheels n d four order G connected (wheel_free_regular hG conf reg)
      · push Not at connected
        obtain ⟨W,wd,bad⟩ := connected
        have minimum v : 4 ≤ (G.neighborSet v).ncard := reg v ▸ four
        have lower : 4 ≤ W.card := by
          by_contra! small
          exact bad (canonical_four_connected hG minimum W (by omega))
        have five : 5 ≤ d := by omega
        have sharp : 5 ≤ W.card := by
          by_contra! small
          obtain ⟨A,B,ab⟩ := hG.2.1.exists_isBipartiteWith
          have both := separators n G hG conf (fun v => reg v ▸ five) A B ab W (by omega) bad
          exact both.2 ⟨d,hd,reg⟩
        exact regularResidual n G hG conf d hd reg (.inr (.inr ⟨by omega,W,sharp,wd,bad⟩))
    · exact regularResidual n G hG conf d hd reg (by omega)
  refine ⟨regular,?_⟩
  intro n G hG conf
  by_cases hreg : ∃ d : ℕ, 2 ≤ d ∧ ∀ v, (G.neighborSet v).ncard = d
  · obtain ⟨d,hd,reg⟩ := hreg
    exact ⟨d,d,regular n G hG conf d hd reg⟩
  · exact irregularResidual n G hG conf hreg (canonical_four_connected hG)
      (fun minimum A B ab W size bad => (separators n G hG conf minimum A B ab W size bad).1)

end

end OMA.R_arxiv_2602_07331_R1
