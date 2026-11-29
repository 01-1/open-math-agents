import OMAStatements.S_opg_extremal_problem_on_the_number_of_tree_endomorphism

-- Problem: Extremal problem on the number of tree endomorphism
-- Upstream: formal-conjectures statements/opg-extremal-problem-on-the-number-of-tree-endomorphism.lean:0
-- Credit: @rodolfoquint

namespace TreeEndoProof

open OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism

abbrev starG (n : ℕ) : SimpleGraph (Fin n) :=
  OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph n

abbrev pathG (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.pathGraph n

/-! ### Module A: Homomorphism counts, `starG`, `pathG`, and `RTree` bridge -/

noncomputable def hom {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (G : SimpleGraph β) : ℕ :=
  Nat.card (H →g G)

noncomputable def homRoot {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (r : α) (G : SimpleGraph β) (x : β) : ℕ :=
  Nat.card {f : H →g G // f r = x}

lemma hom_congr {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {H₁ : SimpleGraph α₁} {H₂ : SimpleGraph α₂} {G₁ : SimpleGraph β₁} {G₂ : SimpleGraph β₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) : hom H₁ G₁ = hom H₂ G₂ := by
  unfold hom
  refine Nat.card_congr ?_
  exact
    { toFun := fun f => (eG.toHom.comp f).comp eH.symm.toHom
      invFun := fun g => (eG.symm.toHom.comp g).comp eH.toHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }

lemma homRoot_congr {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {H₁ : SimpleGraph α₁} {H₂ : SimpleGraph α₂} {G₁ : SimpleGraph β₁} {G₂ : SimpleGraph β₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) (r : α₁) (x : β₁) :
    homRoot H₁ r G₁ x = homRoot H₂ (eH r) G₂ (eG x) := by
  unfold homRoot
  refine Nat.card_congr ?_
  exact
    { toFun := fun f => ⟨(eG.toHom.comp f.1).comp eH.symm.toHom, by simp [f.2]⟩
      invFun := fun g => ⟨(eG.symm.toHom.comp g.1).comp eH.toHom, by simp [g.2]⟩
      left_inv := fun f => by ext a; simp
      right_inv := fun g => by ext a; simp }

lemma hom_eq_sum_homRoot {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (r : α) (G : SimpleGraph β) :
    hom H G = ∑ x : β, homRoot H r G x := by
  classical
  have heq : (H →g G) ≃ Σ x : β, {f : H →g G // f r = x} :=
    { toFun := fun f => ⟨f r, ⟨f, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, ⟨f, hf⟩⟩ => by subst hf; rfl }
  calc hom H G = Nat.card (Σ x : β, {f : H →g G // f r = x}) := Nat.card_congr heq
    _ = Fintype.card (Σ x : β, {f : H →g G // f r = x}) := Nat.card_eq_fintype_card
    _ = ∑ x : β, Fintype.card {f : H →g G // f r = x} := Fintype.card_sigma
    _ = ∑ x : β, homRoot H r G x := by
          refine Finset.sum_congr rfl fun x _ => (Nat.card_eq_fintype_card).symm

lemma starG_adj {n : ℕ} {x y : Fin n} :
    (starG n).Adj x y ↔ x ≠ y ∧ (x.val = 0 ∨ y.val = 0) := by
  simp [starG, OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph,
    SimpleGraph.fromRel_adj, or_comm, or_self]

lemma starG_degree_zero {n : ℕ} (hn : 1 ≤ n) [DecidableRel (starG n).Adj] :
    (starG n).degree ⟨0, hn⟩ = n - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (starG n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, starG_adj, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

lemma starG_degree_ne_zero {n : ℕ} (hn : 1 ≤ n) [DecidableRel (starG n).Adj]
    {x : Fin n} (hx : x.val ≠ 0) : (starG n).degree x = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (starG n).neighborFinset x = {⟨0, hn⟩} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, starG_adj, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hx0 | hy0⟩
      · exact absurd hx0 hx
      · exact Fin.ext hy0
    · rintro rfl
      exact ⟨fun h => hx (congrArg Fin.val h), Or.inr rfl⟩
  rw [hset, Finset.card_singleton]

lemma hom_starG_eq {m : ℕ} (hm : 1 ≤ m) {β : Type*} [Fintype β]
    (G : SimpleGraph β) [DecidableRel G.Adj] :
    hom (starG m) G = ∑ x : β, (G.degree x) ^ (m - 1) := by
  classical
  let c0 : Fin m := ⟨0, hm⟩
  rw [hom_eq_sum_homRoot (starG m) c0 G]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : {f : starG m →g G // f c0 = x} ≃ ({i : Fin m // i ≠ c0} → G.neighborSet x) :=
    { toFun := fun f i =>
        ⟨f.1 i.1, (SimpleGraph.mem_neighborSet G x (f.1 i.1)).mpr (by
          rcases f with ⟨f, hf⟩; dsimp only; rw [← hf]
          exact f.map_rel (starG_adj.mpr ⟨i.2.symm, Or.inl rfl⟩))⟩
      invFun := fun g =>
        ⟨{ toFun := fun i => if hi : i = c0 then x else (g ⟨i, hi⟩).1
           map_rel' := by
             intro a b hab
             rw [starG_adj] at hab
             rcases hab with ⟨hne, ha0 | hb0⟩
             · have ha : a = c0 := Fin.ext ha0
               have hb : b ≠ c0 := fun h => hne (ha.trans h.symm)
               simp only [ha, ↓reduceDIte, hb]
               exact (SimpleGraph.mem_neighborSet G x _).mp (g ⟨b, hb⟩).2
             · have hb : b = c0 := Fin.ext hb0
               have ha : a ≠ c0 := fun h => hne (h.trans hb.symm)
               simp only [ha, ↓reduceDIte, hb]
               exact ((SimpleGraph.mem_neighborSet G x _).mp (g ⟨a, ha⟩).2).symm },
         by simp⟩
      left_inv := fun f => by
        apply Subtype.ext; ext i
        by_cases hi : i = c0
        · simp [hi, f.2]
        · simp [hi]
      right_inv := fun g => by
        funext i
        apply Subtype.ext
        simp [i.2] }
  rw [homRoot, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun]
  have h1 : Fintype.card (G.neighborSet x) = G.degree x := by
    rw [SimpleGraph.card_neighborSet_eq_degree]
  have h2 : Fintype.card {i : Fin m // i ≠ c0} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [h1, h2]

lemma hom_starG_self {n : ℕ} (hn : 2 ≤ n) :
    hom (starG n) (starG n) = (n - 1) ^ (n - 1) + (n - 1) := by
  classical
  rw [hom_starG_eq (by omega : 1 ≤ n)]
  let c0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  rw [starG_degree_zero (by omega : 1 ≤ n)]
  have hrest : ∑ x ∈ Finset.univ.erase c0, ((starG n).degree x) ^ (n - 1) = n - 1 := by
    have h1 : ∀ x ∈ Finset.univ.erase c0, ((starG n).degree x) ^ (n - 1) = 1 := by
      intro x hx
      have hne : x ≠ c0 := (Finset.mem_erase.mp hx).1
      have hval : x.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [starG_degree_ne_zero (by omega : 1 ≤ n) hval, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, smul_eq_mul, mul_one]
  rw [hrest]

lemma pathG_degree_zero {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathG n).Adj] :
    (pathG n).degree ⟨0, by omega⟩ = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (pathG n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, pathG, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

lemma pathG_degree_last {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathG n).Adj] :
    (pathG n).degree ⟨n - 1, by omega⟩ = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (pathG n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, pathG, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    have hy := y.isLt
    omega
  rw [hset, Finset.card_singleton]

lemma pathG_degree_inner {n : ℕ} {x : Fin n} (h0 : 0 < x.val) (hl : x.val + 1 < n)
    [DecidableRel (pathG n).Adj] : (pathG n).degree x = 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (pathG n).neighborFinset x = {⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, pathG, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_pair]
  intro h; have := congrArg Fin.val h; simp at this

lemma hom_starG_pathG {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    hom (starG m) (pathG n) = (n - 2) * 2 ^ (m - 1) + 2 := by
  classical
  rw [hom_starG_eq hm]
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hne : zn ≠ z0 := fun h => by have := congrArg Fin.val h; simp [z0, zn] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ zn⟩)]
  rw [pathG_degree_zero hn, pathG_degree_last hn, one_pow]
  have hinner : ∑ x ∈ (Finset.univ.erase z0).erase zn, ((pathG n).degree x) ^ (m - 1) =
      (n - 2) * 2 ^ (m - 1) := by
    have h2 : ∀ x ∈ (Finset.univ.erase z0).erase zn, ((pathG n).degree x) ^ (m - 1) = 2 ^ (m - 1) := by
      intro x hx
      have hx1 : x.val ≠ n - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hx0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
      have h0 : 0 < x.val := by omega
      have hl : x.val + 1 < n := by have := x.isLt; omega
      rw [pathG_degree_inner h0 hl]
    rw [Finset.sum_congr rfl h2, Finset.sum_const]
    have hcard : ((Finset.univ.erase z0).erase zn).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ zn⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
      omega
    rw [hcard, smul_eq_mul]
  rw [hinner]
  omega

/-! ### Recursive Rooted Tree (`RTree`) and Bridge from `SimpleGraph.IsTree` -/

inductive RTree where
  | node : List RTree → RTree

def RTree.isLeaf : RTree → Bool
  | .node [] => true
  | .node (_ :: _) => false

def RTree.size : RTree → ℕ
  | .node cs => 1 + (cs.map RTree.size).sum

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with | node cs => simp [RTree.size]

lemma RTree.isLeaf_iff_size_eq_one (t : RTree) : t.isLeaf = true ↔ t.size = 1 := by
  cases t with
  | node cs =>
    cases cs with
    | nil => simp [RTree.isLeaf, RTree.size]
    | cons c cs' =>
      have := RTree.size_pos c
      simp [RTree.isLeaf, RTree.size]
      omega

def RTree.nonRootLeaves : RTree → ℕ
  | .node cs => (cs.map fun c => if c.isLeaf then 1 else c.nonRootLeaves).sum

def RTree.homVec {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj] :
    RTree → β → ℕ
  | .node cs => fun x => (cs.map fun c => ∑ y ∈ G.neighborFinset x, c.homVec G y).prod

def RTree.hom {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj] (t : RTree) : ℕ :=
  ∑ x : β, t.homVec G x

lemma RTree.homVec_leaf {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj] (x : β) :
    (RTree.node []).homVec G x = 1 := by
  simp [RTree.homVec]

lemma RTree.homVec_node {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (cs : List RTree) (x : β) :
    (RTree.node cs).homVec G x = (cs.map fun c => ∑ y ∈ G.neighborFinset x, c.homVec G y).prod := by
  simp [RTree.homVec]

lemma RTree.homVec_pos {β : Type*} [Fintype β] {G : SimpleGraph β} [DecidableRel G.Adj]
    (hG : ∀ x : β, 0 < G.degree x) (t : RTree) (x : β) : 0 < t.homVec G x := by
  match t with
  | .node cs =>
    rw [RTree.homVec_node]
    refine List.prod_pos fun a ha => ?_
    rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
    have hdeg := hG x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    rcases Finset.card_pos.mp hdeg with ⟨y, hy⟩
    have hcy : 0 < c.homVec G y := RTree.homVec_pos hG c y
    exact Nat.lt_of_lt_of_le hcy (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
termination_by t.size
decreasing_by
  have hmem : c.size ≤ (cs.map RTree.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  simp [RTree.size]
  omega

lemma list_map_toList_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]

lemma list_map_toList_prod {α M : Type*} [CommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]

/-! ### Tree component decomposition around a root `r` -/

noncomputable def treePath {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (u v : α) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (u v : α) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_eq {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {u v : α}
    (p : T.Walk u v) (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma treePath_self {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (u : α) :
    treePath hT u u = SimpleGraph.Walk.nil :=
  (treePath_eq hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

def treeComp {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (r u : α) : Set α :=
  {w : α | r ∉ (treePath hT u w).support}

lemma self_mem_treeComp {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {r u : α} (h : T.Adj r u) :
    u ∈ treeComp hT r u := by
  simp [treeComp, treePath_self, h.ne]

lemma root_not_mem_treeComp {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (r u : α) :
    r ∉ treeComp hT r u := by
  simp [treeComp, SimpleGraph.Walk.end_mem_support]

lemma treeComp_of_mem_support {α : Type*} [DecidableEq α] {T : SimpleGraph α} (hT : T.IsTree)
    {r u w z : α} (hw : w ∈ treeComp hT r u) (hz : z ∈ (treePath hT u w).support) :
    z ∈ treeComp hT r u := by
  have hp := treePath_isPath hT u w
  have htake_path : ((treePath hT u w).takeUntil z hz).IsPath := hp.takeUntil hz
  have heq := treePath_eq hT ((treePath hT u w).takeUntil z hz) htake_path
  intro hr
  rw [← heq] at hr
  exact hw (SimpleGraph.Walk.support_takeUntil_subset_support _ hz hr)

lemma treeComp_isTree {α : Type*} [DecidableEq α] {T : SimpleGraph α} (hT : T.IsTree)
    {r u : α} (h : T.Adj r u) :
    (T.induce (treeComp hT r u)).IsTree := by
  have : Nonempty (treeComp hT r u) := ⟨⟨u, self_mem_treeComp hT h⟩⟩
  refine ⟨?_, ?_⟩
  · refine SimpleGraph.Connected.mk ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hreach : ∀ x (hx : x ∈ treeComp hT r u),
        (T.induce (treeComp hT r u)).Reachable ⟨u, self_mem_treeComp hT h⟩ ⟨x, hx⟩ := by
      intro x hx
      have hsub : ∀ z ∈ (treePath hT u x).support, z ∈ treeComp hT r u :=
        fun z hz => treeComp_of_mem_support hT hx hz
      exact ⟨(treePath hT u x).induce (treeComp hT r u) hsub⟩
    exact (hreach a ha).symm.trans (hreach b hb)
  · intro v c hc
    have hmap : (c.map (SimpleGraph.Embedding.induce (G := T) (treeComp hT r u)).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := T) (treeComp hT r u)).injective
    exact hT.isAcyclic _ hmap

lemma exists_unique_treeComp {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {r w : α} (hw : w ≠ r) :
    ∃! u : α, T.Adj r u ∧ w ∈ treeComp hT r u := by
  have hp := treePath_isPath hT r w
  cases hpe : treePath hT r w with
  | nil => exact absurd rfl hw.symm
  | @cons _ u _ hadj p' =>
    rw [hpe] at hp
    have hp'_path : p'.IsPath := hp.of_cons
    have hr_not : r ∉ p'.support := by
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hp'_eq : p' = treePath hT u w := treePath_eq hT p' hp'_path
    refine ⟨u, ⟨hadj, ?_⟩, ?_⟩
    · simp only [treeComp, Set.mem_ofPred_eq, ← hp'_eq]; exact hr_not
    · rintro u' ⟨hadj', hu'⟩
      have hcons_path : (SimpleGraph.Walk.cons hadj' (treePath hT u' w)).IsPath :=
        SimpleGraph.Walk.IsPath.cons (treePath_isPath hT u' w) hu'
      have hcons_eq : SimpleGraph.Walk.cons hadj' (treePath hT u' w) = treePath hT r w :=
        treePath_eq hT _ hcons_path
      rw [hpe] at hcons_eq
      exact (SimpleGraph.Walk.cons.inj hcons_eq).1

lemma treeComp_no_cross_edge {α : Type*} [DecidableEq α] {T : SimpleGraph α} (hT : T.IsTree)
    {r u1 u2 v1 v2 : α} (hu1 : T.Adj r u1) (hu2 : T.Adj r u2) (hne : u1 ≠ u2)
    (hv1 : v1 ∈ treeComp hT r u1) (hv2 : v2 ∈ treeComp hT r u2) : ¬ T.Adj v1 v2 := by
  intro hadj
  have h1 : ∀ z ∈ (treePath hT u1 v1).support, z ∈ treeComp hT r u1 :=
    fun z hz => treeComp_of_mem_support hT hv1 hz
  have hdisj : ∀ z, z ∈ treeComp hT r u1 → z ∈ treeComp hT r u2 → False := by
    intro z hz1 hz2
    have hzr : z ≠ r := fun h => root_not_mem_treeComp hT r u1 (h ▸ hz1)
    rcases exists_unique_treeComp hT hzr with ⟨u, _, huniq⟩
    exact hne ((huniq u1 ⟨hu1, hz1⟩).trans (huniq u2 ⟨hu2, hz2⟩).symm)
  have hv2_not_in_p1 : v2 ∉ (treePath hT u1 v1).support := fun hm => hdisj v2 (h1 v2 hm) hv2
  have hp1_ext : ((treePath hT u1 v1).concat hadj).IsPath := by
    have hnd := (treePath_isPath hT u1 v1).support_nodup
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
    exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton v2, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hv2_not_in_p1 (heq ▸ hx)⟩
  have hr_not_in_ext : r ∉ ((treePath hT u1 v1).concat hadj).support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | rfl)
    · exact hv1 hm
    · exact root_not_mem_treeComp hT r u2 hv2
  have hpath1 : (SimpleGraph.Walk.cons hu1 ((treePath hT u1 v1).concat hadj)).IsPath :=
    SimpleGraph.Walk.IsPath.cons hp1_ext hr_not_in_ext
  have hpath2 : (SimpleGraph.Walk.cons hu2 (treePath hT u2 v2)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (treePath_isPath hT u2 v2) hv2
  have heq := (treePath_eq hT _ hpath1).trans (treePath_eq hT _ hpath2).symm
  exact hne (SimpleGraph.Walk.cons.inj heq).1

lemma treeComp_adj_root_eq {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {r u w : α}
    (hu : T.Adj r u) (hw : w ∈ treeComp hT r u) (hrw : T.Adj r w) : w = u := by
  have hw_ne : w ≠ r := hrw.ne.symm
  have h1 : w ∈ treeComp hT r w := self_mem_treeComp hT hrw
  rcases exists_unique_treeComp hT hw_ne with ⟨u0, _, huniq⟩
  exact (huniq w ⟨hrw, h1⟩).trans (huniq u ⟨hu, hw⟩).symm

private lemma sigma_sub_ext {β γ : Type*} {p : β → Prop} {q : γ → β}
    {a b : {y : β // p y}} {fa : {g : γ // q g = a.1}} {fb : {g : γ // q g = b.1}}
    (h1 : a = b) (h2 : fa.1 = fb.1) :
    (⟨a, fa⟩ : Σ y : {y : β // p y}, {g : γ // q g = y.1}) = ⟨b, fb⟩ := by
  subst h1; congr 1; exact Subtype.ext h2

private lemma exists_neighbor_treeComp {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (r w : α) (hw : w ≠ r) :
    ∃ u : T.neighborFinset r, w ∈ treeComp hT r u.1 := by
  rcases exists_unique_treeComp hT hw with ⟨u, ⟨hadj, hmem⟩, _⟩
  exact ⟨⟨u, (SimpleGraph.mem_neighborFinset T r u).mpr hadj⟩, hmem⟩

open Classical in
private noncomputable def homRoot_tree_invFun {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (r : α)
    (G : SimpleGraph β) [DecidableRel G.Adj] (x : β)
    (gs : ∀ u : T.neighborFinset r,
      Σ y : G.neighborFinset x,
        {g : T.induce (treeComp hT r u.1) →g G //
          g ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ = y.1}) :
    {f : T →g G // f r = x} := by
  have hgs_eq : ∀ {u1 u2 : T.neighborFinset r}
      (heq : u1 = u2) {w : α} (hw1 : w ∈ treeComp hT r u1.1) (hw2 : w ∈ treeComp hT r u2.1),
      (gs u1).2.1 ⟨w, hw1⟩ = (gs u2).2.1 ⟨w, hw2⟩ := by
    intro u1 u2 heq w hw1 hw2
    subst heq; rfl
  refine ⟨{ toFun := fun w =>
             if hw : w = r then x
             else
               let u := (exists_neighbor_treeComp hT r w hw).choose
               (gs u).2.1 ⟨w, (exists_neighbor_treeComp hT r w hw).choose_spec⟩
            map_rel' := ?_ }, by simp⟩
  intro a b hab
  by_cases ha : a = r
  · subst ha
    have hb : b ≠ a := hab.ne.symm
    simp only [↓reduceDIte, hb]
    set u := (exists_neighbor_treeComp hT a b hb).choose
    have hbu : b ∈ treeComp hT a u.1 := (exists_neighbor_treeComp hT a b hb).choose_spec
    have heq_bu : b = u.1 := treeComp_adj_root_eq hT
      ((SimpleGraph.mem_neighborFinset T a u.1).mp u.2) hbu hab
    have hgx : (gs u).2.1 ⟨b, hbu⟩ = (gs u).1.1 := by
      have hsub : (⟨b, hbu⟩ : treeComp hT a u.1) =
          ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T a u.1).mp u.2)⟩ :=
        Subtype.ext heq_bu
      rw [hsub, (gs u).2.2]
    rw [hgx]
    exact (SimpleGraph.mem_neighborFinset G x _).mp (gs u).1.2
  · by_cases hb : b = r
    · subst hb
      simp only [ha, ↓reduceDIte]
      set u := (exists_neighbor_treeComp hT b a ha).choose
      have hau : a ∈ treeComp hT b u.1 := (exists_neighbor_treeComp hT b a ha).choose_spec
      have heq_au : a = u.1 := treeComp_adj_root_eq hT
        ((SimpleGraph.mem_neighborFinset T b u.1).mp u.2) hau hab.symm
      have hgx : (gs u).2.1 ⟨a, hau⟩ = (gs u).1.1 := by
        have hsub : (⟨a, hau⟩ : treeComp hT b u.1) =
            ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T b u.1).mp u.2)⟩ :=
          Subtype.ext heq_au
        rw [hsub, (gs u).2.2]
      rw [hgx]
      exact ((SimpleGraph.mem_neighborFinset G x _).mp (gs u).1.2).symm
    · simp only [ha, hb, ↓reduceDIte]
      set ua := (exists_neighbor_treeComp hT r a ha).choose
      set ub := (exists_neighbor_treeComp hT r b hb).choose
      have hau : a ∈ treeComp hT r ua.1 := (exists_neighbor_treeComp hT r a ha).choose_spec
      have hbu : b ∈ treeComp hT r ub.1 := (exists_neighbor_treeComp hT r b hb).choose_spec
      have huab : ua = ub := by
        by_contra hne
        exact treeComp_no_cross_edge hT
          ((SimpleGraph.mem_neighborFinset T r ua.1).mp ua.2)
          ((SimpleGraph.mem_neighborFinset T r ub.1).mp ub.2)
          (fun h => hne (Subtype.ext h)) hau hbu hab
      have hbu' : b ∈ treeComp hT r ua.1 := huab ▸ hbu
      rw [hgs_eq huab.symm hbu hbu']
      exact (gs ua).2.1.map_rel (a := ⟨a, hau⟩) (b := ⟨b, hbu'⟩) hab

open Classical in
private lemma homRoot_tree_invFun_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (r : α)
    (G : SimpleGraph β) [DecidableRel G.Adj] (x : β)
    (gs : ∀ u : T.neighborFinset r,
      Σ y : G.neighborFinset x,
        {g : T.induce (treeComp hT r u.1) →g G //
          g ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ = y.1})
    (u : T.neighborFinset r) {w : α} (hw : w ∈ treeComp hT r u.1) :
    (homRoot_tree_invFun hT r G x gs).1 w = (gs u).2.1 ⟨w, hw⟩ := by
  have hne : w ≠ r := fun h => root_not_mem_treeComp hT r u.1 (h ▸ hw)
  unfold homRoot_tree_invFun
  change (if hw' : w = r then x else
    (gs (exists_neighbor_treeComp hT r w hw').choose).2.1
      ⟨w, (exists_neighbor_treeComp hT r w hw').choose_spec⟩) = _
  rw [dif_neg hne]
  have hgs_eq : ∀ {u1 u2 : T.neighborFinset r}
      (heq : u1 = u2) {z : α} (hz1 : z ∈ treeComp hT r u1.1) (hz2 : z ∈ treeComp hT r u2.1),
      (gs u1).2.1 ⟨z, hz1⟩ = (gs u2).2.1 ⟨z, hz2⟩ := by
    intro u1 u2 heq z hz1 hz2; subst heq; rfl
  set u' := (exists_neighbor_treeComp hT r w hne).choose
  have hw' : w ∈ treeComp hT r u'.1 := (exists_neighbor_treeComp hT r w hne).choose_spec
  rcases exists_unique_treeComp hT hne with ⟨u0, _, huniq⟩
  refine hgs_eq (Subtype.ext ?_) hw' hw
  exact (huniq u'.1 ⟨(SimpleGraph.mem_neighborFinset T r u'.1).mp u'.2, hw'⟩).trans
    (huniq u.1 ⟨(SimpleGraph.mem_neighborFinset T r u.1).mp u.2, hw⟩).symm

open Classical in
private noncomputable def homRoot_tree_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (r : α)
    (G : SimpleGraph β) [DecidableRel G.Adj] (x : β) :
    {f : T →g G // f r = x} ≃
      ∀ u : T.neighborFinset r,
        Σ y : G.neighborFinset x,
          {g : T.induce (treeComp hT r u.1) →g G //
            g ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ = y.1} :=
  { toFun := fun f u =>
      ⟨⟨f.1 u.1, (SimpleGraph.mem_neighborFinset G x (f.1 u.1)).mpr (by
          rcases f with ⟨f, hf⟩; dsimp only; rw [← hf]
          exact f.map_rel ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))⟩,
       ⟨f.1.comp (SimpleGraph.Embedding.induce (treeComp hT r u.1)).toHom, rfl⟩⟩
    invFun := homRoot_tree_invFun hT r G x
    left_inv := fun f => by
      apply Subtype.ext; ext w
      by_cases hw : w = r
      · subst w; exact (homRoot_tree_invFun hT r G x _).2.trans f.2.symm
      · rcases exists_unique_treeComp hT hw with ⟨u, ⟨hadj, hmem⟩, _⟩
        exact homRoot_tree_invFun_apply hT r G x _
          ⟨u, (SimpleGraph.mem_neighborFinset T r u).mpr hadj⟩ hmem
    right_inv := fun gs => by
      funext u
      have hu_mem := self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)
      have hfst_val : (homRoot_tree_invFun hT r G x gs).1 u.1 = (gs u).1.1 := by
        rw [homRoot_tree_invFun_apply hT r G x gs u hu_mem, (gs u).2.2]
      dsimp only
      refine Eq.trans ?_ (Sigma.eta (gs u))
      refine sigma_sub_ext
        (q := fun g : T.induce (treeComp hT r u.1) →g G => g ⟨u.1, hu_mem⟩)
        (Subtype.ext hfst_val) ?_
      ext ⟨w, hw⟩
      exact homRoot_tree_invFun_apply hT r G x gs u hw }

open Classical in
lemma homRoot_tree_step {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (r : α)
    (G : SimpleGraph β) [DecidableRel G.Adj] (x : β) :
    homRoot T r G x =
      ∏ u ∈ (T.neighborFinset r).attach,
        ∑ y ∈ G.neighborFinset x,
          homRoot (T.induce (treeComp hT r u.1))
            ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ G y := by
  let F (u : T.neighborFinset r) :=
    Σ y : G.neighborFinset x,
      {g : T.induce (treeComp hT r u.1) →g G //
        g ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ = y.1}
  have heq : {f : T →g G // f r = x} ≃ ∀ u : T.neighborFinset r, F u :=
    homRoot_tree_equiv hT r G x
  calc homRoot T r G x
      = Fintype.card (∀ u : T.neighborFinset r, F u) := by
          rw [homRoot, Nat.card_congr heq, Nat.card_eq_fintype_card]
    _ = ∏ u : T.neighborFinset r, Fintype.card (F u) := Fintype.card_pi
    _ = ∏ u ∈ (T.neighborFinset r).attach,
          ∑ y ∈ G.neighborFinset x,
            homRoot (T.induce (treeComp hT r u.1))
              ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ G y := by
          rw [← Finset.prod_coe_sort_eq_attach]
          refine Finset.prod_congr rfl fun u _ => ?_
          rw [Fintype.card_sigma, Finset.sum_coe_sort (G.neighborFinset x)
            (fun y => Fintype.card {g : T.induce (treeComp hT r u.1) →g G //
              g ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ = y})]
          refine Finset.sum_congr rfl fun y _ => (Nat.card_eq_fintype_card).symm

open Classical in
lemma treeComp_card_lt {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) (r u : α) :
    Fintype.card (treeComp hT r u) < Fintype.card α := by
  have hsub : (Finset.univ.filter (· ∈ treeComp hT r u)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have hr : r ∈ Finset.univ.filter (· ∈ treeComp hT r u) := by
      rw [h]; exact Finset.mem_univ r
    exact root_not_mem_treeComp hT r u (Finset.mem_filter.mp hr).2
  simpa [Fintype.card_subtype] using Finset.card_lt_card hsub

lemma sigma_ext_subtype {ι α : Type*} {P : ι → α → Prop} {u1 u2 : ι} (hu : u1 = u2)
    {w : α} (h1 : P u1 w) (h2 : P u2 w) :
    (⟨u1, ⟨w, h1⟩⟩ : Σ i : ι, {x : α // P i x}) = ⟨u2, ⟨w, h2⟩⟩ := by
  subst hu; rfl

open Classical in
lemma sum_card_treeComp {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : α) :
    1 + ∑ u ∈ T.neighborFinset r, Fintype.card (treeComp hT r u) = Fintype.card α := by
  have hcard : Fintype.card {w : α // w ≠ r} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨r⟩
  have hpart : Fintype.card {w : α // w ≠ r} =
      ∑ u ∈ T.neighborFinset r, Fintype.card (treeComp hT r u) := by
    have heq : {w : α // w ≠ r} ≃ Σ u : T.neighborFinset r, treeComp hT r u.1 :=
      { toFun := fun ⟨w, hw⟩ =>
          let h := exists_unique_treeComp hT hw
          ⟨⟨h.choose, (SimpleGraph.mem_neighborFinset T r _).mpr h.choose_spec.1.1⟩,
           ⟨w, h.choose_spec.1.2⟩⟩
        invFun := fun ⟨u, ⟨w, hw⟩⟩ =>
          ⟨w, fun h => root_not_mem_treeComp hT r u.1 (h ▸ hw)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨u, ⟨w, hw⟩⟩ => by
          have hne : w ≠ r := fun h => root_not_mem_treeComp hT r u.1 (h ▸ hw)
          have h := exists_unique_treeComp hT hne
          have hu : (⟨h.choose, (SimpleGraph.mem_neighborFinset T r _).mpr h.choose_spec.1.1⟩ :
              T.neighborFinset r) = u :=
            Subtype.ext (h.choose_spec.2 u.1 ⟨(SimpleGraph.mem_neighborFinset T r u.1).mp u.2, hw⟩).symm
          exact sigma_ext_subtype (P := fun (u : T.neighborFinset r) w => w ∈ treeComp hT r u.1) hu _ _ }
    rw [Fintype.card_congr heq, Fintype.card_sigma,
      Finset.sum_coe_sort (T.neighborFinset r) (fun u => Fintype.card (treeComp hT r u))]
  omega

open Classical in
lemma treeComp_degree_eq {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    [DecidableRel T.Adj] (hT : T.IsTree) {r u : α} (hu : T.Adj r u)
    (w : treeComp hT r u) (hwu : w.1 ≠ u) :
    (T.induce (treeComp hT r u)).degree w = T.degree w.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y1 _ y2 _ h; exact Subtype.ext h
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    have hzr : z ≠ r := by
      rintro rfl
      exact hwu (treeComp_adj_root_eq hT hu w.2 hz.symm)
    have hzu : z ∈ treeComp hT r u := by
      rcases exists_unique_treeComp hT hzr with ⟨u', ⟨hu', hzu'⟩, _⟩
      by_cases heq : u' = u
      · exact heq ▸ hzu'
      · exact absurd hz (treeComp_no_cross_edge hT hu hu' (Ne.symm heq) w.2 hzu')
    exact ⟨⟨z, hzu⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz, rfl⟩

open Classical in
lemma treeComp_card_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    [DecidableRel T.Adj] (hT : T.IsTree) {r u : α} (hu : T.Adj r u) :
    Fintype.card (treeComp hT r u) = 1 ↔ T.degree u = 1 := by
  constructor
  · intro h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : T.neighborFinset u = {r} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro huz
        by_contra hzr
        rcases exists_unique_treeComp hT hzr with ⟨u', ⟨hu', hzu'⟩, _⟩
        have heq : u' = u := by
          by_contra hne
          exact treeComp_no_cross_edge hT hu hu' (Ne.symm hne) (self_mem_treeComp hT hu) hzu' huz
        have hzu : z ∈ treeComp hT r u := heq ▸ hzu'
        have huniq : (⟨z, hzu⟩ : treeComp hT r u) = ⟨u, self_mem_treeComp hT hu⟩ :=
          Fintype.card_le_one_iff.mp (le_of_eq h1) _ _
        exact huz.ne.symm (congrArg Subtype.val huniq)
      · rintro rfl; exact hu.symm
    rw [hset, Finset.card_singleton]
  · intro hd1
    have hset : T.neighborFinset u = {r} := by
      have hr_mem : r ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u r).mpr hu.symm
      have hcard : (T.neighborFinset u).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
      rw [hx] at hr_mem ⊢
      rw [Finset.mem_singleton.mp hr_mem]
    have hsub : ∀ w : treeComp hT r u, w = ⟨u, self_mem_treeComp hT hu⟩ := by
      intro ⟨w, hw⟩
      apply Subtype.ext
      by_contra hwu
      cases hpe : treePath hT u w with
      | nil => exact hwu rfl
      | @cons _ z _ huz p' =>
        have hzr : z = r := by
          have : z ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u z).mpr huz
          rw [hset, Finset.mem_singleton] at this
          exact this
        subst hzr
        exact hw (by rw [hpe]; simp)
    exact Fintype.card_eq_one_iff.mpr ⟨⟨u, self_mem_treeComp hT hu⟩, hsub⟩

open Classical in
lemma exists_rtree_of_isTree :
    ∀ (k : ℕ) {α : Type} [Fintype α] [DecidableEq α] (T : SimpleGraph α) [DecidableRel T.Adj],
      T.IsTree → Fintype.card α = k → ∀ r : α,
      ∃ t : RTree,
        t.size = Fintype.card α ∧
        t.nonRootLeaves = (Finset.univ.filter fun w : α => w ≠ r ∧ T.degree w = 1).card ∧
        (∀ {β : Type} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj] (x : β),
          t.homVec G x = homRoot T r G x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α _ _ T _ hT hk r
    have hrec : ∀ u : T.neighborFinset r,
        ∃ t : RTree,
          t.size = Fintype.card (treeComp hT r u.1) ∧
          t.nonRootLeaves = (Finset.univ.filter fun w : treeComp hT r u.1 =>
            w.1 ≠ u.1 ∧ (T.induce (treeComp hT r u.1)).degree w = 1).card ∧
          (∀ {β : Type} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj] (x : β),
            t.homVec G x = homRoot (T.induce (treeComp hT r u.1))
              ⟨u.1, self_mem_treeComp hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ G x) := by
      intro u
      have hu_adj := (SimpleGraph.mem_neighborFinset T r u.1).mp u.2
      have hlt : Fintype.card (treeComp hT r u.1) < k := hk ▸ treeComp_card_lt hT r u.1
      have hres := ih (Fintype.card (treeComp hT r u.1)) hlt
        (T.induce (treeComp hT r u.1)) (treeComp_isTree hT hu_adj) rfl
        ⟨u.1, self_mem_treeComp hT hu_adj⟩
      rcases hres with ⟨tu, hsz, hlv, hhv⟩
      refine ⟨tu, hsz, ?_, hhv⟩
      convert hlv using 2
      ext w; simp [Subtype.ext_iff]
    choose tOf ht_sz ht_lv ht_hv using hrec
    let us : List (T.neighborFinset r) := (T.neighborFinset r).attach.toList
    refine ⟨RTree.node (us.map tOf), ?_, ?_, ?_⟩
    · -- size
      simp only [RTree.size, List.map_map]
      have hsum : (us.map (RTree.size ∘ tOf)).sum =
          ∑ u ∈ (T.neighborFinset r).attach, Fintype.card (treeComp hT r u.1) := by
        rw [list_map_toList_sum]
        exact Finset.sum_congr rfl fun u _ => ht_sz u
      rw [hsum]
      have h2 : ∑ u ∈ (T.neighborFinset r).attach, Fintype.card (treeComp hT r u.1) =
          ∑ u ∈ T.neighborFinset r, Fintype.card (treeComp hT r u) :=
        Finset.sum_attach (T.neighborFinset r) (fun u => Fintype.card (treeComp hT r u))
      rw [h2]
      exact sum_card_treeComp hT r
    · -- nonRootLeaves
      simp only [RTree.nonRootLeaves, List.map_map]
      have hsum : (us.map ((fun c => if c.isLeaf = true then 1 else c.nonRootLeaves) ∘ tOf)).sum =
          ∑ u ∈ (T.neighborFinset r).attach,
            (Finset.univ.filter fun w : treeComp hT r u.1 => T.degree w.1 = 1).card := by
        rw [list_map_toList_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Function.comp_apply]
        have hu_adj := (SimpleGraph.mem_neighborFinset T r u.1).mp u.2
        have hleaf_iff : (tOf u).isLeaf = true ↔ Fintype.card (treeComp hT r u.1) = 1 := by
          rw [RTree.isLeaf_iff_size_eq_one, ht_sz u]
        by_cases h1c : (tOf u).isLeaf = true
        · rw [if_pos h1c]
          have hc1 : Fintype.card (treeComp hT r u.1) = 1 := hleaf_iff.mp h1c
          have hd1 : T.degree u.1 = 1 := (treeComp_card_eq_one_iff hT hu_adj).mp hc1
          have hfilt : (Finset.univ.filter fun w : treeComp hT r u.1 => T.degree w.1 = 1) = Finset.univ := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have heq : w = ⟨u.1, self_mem_treeComp hT hu_adj⟩ :=
              Fintype.card_le_one_iff.mp (le_of_eq hc1) _ _
            rw [heq]; exact hd1
          rw [hfilt, Finset.card_univ, hc1]
        · rw [if_neg h1c, ht_lv u]
          have hcne : Fintype.card (treeComp hT r u.1) ≠ 1 := fun h => h1c (hleaf_iff.mpr h)
          have hdne : T.degree u.1 ≠ 1 := fun h => hcne ((treeComp_card_eq_one_iff hT hu_adj).mpr h)
          congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwu, hdw⟩
            rwa [← treeComp_degree_eq hT hu_adj w hwu]
          · intro hdw
            have hwu : w.1 ≠ u.1 := fun h => hdne (h ▸ hdw)
            exact ⟨hwu, by rwa [treeComp_degree_eq hT hu_adj w hwu]⟩
      rw [hsum]
      have hcard_eq : (∑ u ∈ (T.neighborFinset r).attach,
            (Finset.univ.filter fun w : treeComp hT r u.1 => T.degree w.1 = 1).card) =
          Fintype.card (Σ u : T.neighborFinset r, {w : α // w ∈ treeComp hT r u.1 ∧ T.degree w = 1}) := by
        rw [Fintype.card_sigma, ← Finset.sum_coe_sort_eq_attach]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨w, hw⟩, hdw⟩ => ⟨w, hw, hdw⟩
            invFun := fun ⟨w, hw, hdw⟩ => ⟨⟨w, hw⟩, hdw⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [hcard_eq, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨u, ⟨w, hw, hdw⟩⟩ =>
            ⟨w, fun h => root_not_mem_treeComp hT r u.1 (h ▸ hw), hdw⟩
          invFun := fun ⟨w, hwr, hdw⟩ =>
            let h := exists_unique_treeComp hT hwr
            ⟨⟨h.choose, (SimpleGraph.mem_neighborFinset T r _).mpr h.choose_spec.1.1⟩,
             ⟨w, h.choose_spec.1.2, hdw⟩⟩
          left_inv := fun ⟨u, ⟨w, hw, hdw⟩⟩ => by
            have hwr : w ≠ r := fun h => root_not_mem_treeComp hT r u.1 (h ▸ hw)
            have h := exists_unique_treeComp hT hwr
            have hu : (⟨h.choose, (SimpleGraph.mem_neighborFinset T r _).mpr h.choose_spec.1.1⟩ :
                T.neighborFinset r) = u :=
              Subtype.ext (h.choose_spec.2 u.1 ⟨(SimpleGraph.mem_neighborFinset T r u.1).mp u.2, hw⟩).symm
            exact sigma_ext_subtype
              (P := fun (u : T.neighborFinset r) w => w ∈ treeComp hT r u.1 ∧ T.degree w = 1) hu _ _
          right_inv := fun ⟨_, _, _⟩ => rfl }
    · -- homVec
      intro β _ G _ x
      rw [RTree.homVec_node, homRoot_tree_step hT r G x, List.map_map]
      have hprod : (us.map ((fun c => ∑ y ∈ G.neighborFinset x, c.homVec G y) ∘ tOf)).prod =
          ∏ u ∈ (T.neighborFinset r).attach, ∑ y ∈ G.neighborFinset x, (tOf u).homVec G y :=
        list_map_toList_prod _ _
      rw [hprod]
      refine Finset.prod_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ht_hv u G y

/-! ### Module B: Sidorenko upper bound `hom T G ≤ hom (starG m) G` and `hom T T ≤ hom (starG n) (starG n)` -/

lemma treePath_length_eq_dist {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (u v : α) :
    (treePath hT u v).length = T.dist u v := by
  apply le_antisymm
  · rcases hT.connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
    classical
    have heq : w.bypass = treePath hT u v := treePath_eq hT w.bypass w.bypass_isPath
    rw [← heq, ← hw]
    exact SimpleGraph.Walk.length_bypass_le_length w
  · exact SimpleGraph.dist_le (treePath hT u v)

lemma isTree_iso_starG_of_deg {n : ℕ} (hn : 1 ≤ n) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {c : Fin n} (hc : T.degree c = n - 1) : Nonempty (T ≃g starG n) := by
  classical
  have hadj_all : ∀ x : Fin n, x ≠ c → T.Adj c x := by
    intro x hxc
    have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨hy.ne.symm, Finset.mem_univ y⟩
    have hcard : (T.neighborFinset c).card = (Finset.univ.erase c).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hc,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hxmem : x ∈ T.neighborFinset c := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x⟩
    exact (SimpleGraph.mem_neighborFinset T c x).mp hxmem
  have hno_other : ∀ x y : Fin n, x ≠ c → y ≠ c → ¬ T.Adj x y := by
    intro x y hxc hyc hxy
    have hcx := hadj_all x hxc
    have hcy := hadj_all y hyc
    have hne : x ≠ y := hxy.ne
    let w : T.Walk c c := SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hcy.symm SimpleGraph.Walk.nil))
    have hcyc : w.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · simp [w, SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, hxc, hyc, hne,
          Sym2.eq_iff, Ne.symm hxc, Ne.symm hyc, Ne.symm hne]
      · simp [w]
      · simp [w, hxc, hyc, hne, Ne.symm hxc, Ne.symm hyc, Ne.symm hne]
    exact hT.isAcyclic w hcyc
  let σ : Equiv.Perm (Fin n) := Equiv.swap c ⟨0, hn⟩
  refine ⟨⟨σ, ?_⟩⟩
  intro x y
  simp only [starG_adj]
  have h0c : σ c = ⟨0, hn⟩ := Equiv.swap_apply_left c ⟨0, hn⟩
  have hσ_eq0 : ∀ z : Fin n, (σ z).val = 0 ↔ z = c := by
    intro z
    constructor
    · intro h
      have hz0 : σ z = σ c := (Fin.ext h).trans h0c.symm
      exact σ.injective hz0
    · rintro rfl; simp [h0c]
  constructor
  · rintro ⟨hne, hx0 | hy0⟩
    · have hxc := (hσ_eq0 x).mp hx0
      subst hxc
      exact hadj_all y (fun h => hne (congrArg σ h.symm))
    · have hyc := (hσ_eq0 y).mp hy0
      subst hyc
      exact (hadj_all x (fun h => hne (congrArg σ h))).symm
  · intro hxy
    refine ⟨fun h => hxy.ne (σ.injective h), ?_⟩
    by_cases hxc : x = c
    · left; exact (hσ_eq0 x).mpr hxc
    · by_cases hyc : y = c
      · right; exact (hσ_eq0 y).mpr hyc
      · exact absurd hxy (hno_other x y hxc hyc)

lemma leaf_not_mem_treePath_internal {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {b v : α}
    (hb : T.degree b = 1) (hbv : T.Adj b v) {x y : α} (hxb : x ≠ b) (hyb : y ≠ b) :
    b ∉ (treePath hT x y).support := by
  have huniq_n : ∀ z, T.Adj b z → z = v := by
    intro z hbz
    have hcard : (T.neighborFinset b).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
    have hv : v ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset T b v).mpr hbv
    have hz : z ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset T b z).mpr hbz
    rw [hw, Finset.mem_singleton] at hv hz
    exact hz.trans hv.symm
  -- Induct on any path p with endpoints ≠ b
  have aux : ∀ {u w : α} (p : T.Walk u w), p.IsPath → u ≠ b → w ≠ b → b ∉ p.support := by
    intro u w p hp hu hw
    induction p with
    | nil => simp [hu.symm]
    | @cons u1 u2 w h12 p' ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨hu.symm, ?_⟩
      by_cases hu2 : u2 = b
      · subst hu2
        cases p' with
        | nil => exact absurd rfl hw
        | @cons _ u3 _ h23 p'' =>
          have h1 : u1 = v := huniq_n u1 h12.symm
          have h3 : u3 = v := huniq_n u3 h23
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          have hu1_in : u1 ∈ p''.support := by
            rw [h1, ← h3]; exact SimpleGraph.Walk.start_mem_support p''
          exact absurd (Or.inr hu1_in) hnd.1
      · exact ih hp.of_cons hu2 hw
  exact aux (treePath hT x y) (treePath_isPath hT x y) hxb hyb

lemma dist_leaf_eq {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {b v : α}
    (hb : T.degree b = 1) (hbv : T.Adj b v) {x : α} (hxb : x ≠ b) :
    T.dist b x = 1 + T.dist v x := by
  have hbnot : b ∉ (treePath hT v x).support := by
    by_cases hxv : x = v
    · subst hxv; simp [treePath_self, hbv.ne]
    · exact leaf_not_mem_treePath_internal hT hb hbv hbv.ne.symm hxb
  have hcons : (SimpleGraph.Walk.cons hbv (treePath hT v x)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (treePath_isPath hT v x) hbnot
  have heq := treePath_eq hT _ hcons
  rw [← treePath_length_eq_dist hT b x, ← heq, SimpleGraph.Walk.length_cons,
    treePath_length_eq_dist hT v x]
  omega

lemma exists_two_leaves_or_starG {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    Nonempty (T ≃g starG n) ∨
    ∃ a b u v : Fin n,
      T.degree a = 1 ∧ T.Adj u a ∧ T.degree b = 1 ∧ T.Adj v b ∧
      u ≠ v ∧ a ≠ b ∧ a ≠ v ∧ b ≠ u := by
  classical
  have hne_univ : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
      (fun p => T.dist p.1 p.2) hne_univ with ⟨⟨a, b⟩, _, hmax⟩
  have hpos_dist : 1 ≤ T.dist a b := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have hd01 : 0 < T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      by_contra h0
      have : T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by omega
      exact h01 ((hT.connected.dist_eq_zero_iff).mp this)
    have hle := hmax (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_univ _)
    dsimp only at hle
    omega
  have hab_ne : a ≠ b := by
    intro h; subst h; simp at hpos_dist
  -- Every endpoint of a diameter path has degree 1
  have hend_deg1 : ∀ x y : Fin n, x ≠ y → (∀ p : Fin n × Fin n, T.dist p.1 p.2 ≤ T.dist x y) →
      ∃ u : Fin n, T.Adj u x ∧ T.degree x = 1 := by
    intro x y hxy hmx
    cases hp : treePath hT x y with
    | nil => exact absurd rfl hxy
    | @cons _ u _ hxu p' =>
      refine ⟨u, hxu.symm, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : T.neighborFinset x = {u} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hxw
          by_contra hwu
          have hw_not_mem : w ∉ (treePath hT x y).support := by
            intro hmem
            have hp_is := treePath_isPath hT x y
            rw [hp] at hmem hp_is
            have hw_ne_x : w ≠ x := hxw.ne.symm
            have hw_p' : w ∈ p'.support := by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              exact hmem.resolve_left hw_ne_x
            let q' := p'.takeUntil w hw_p'
            have hq'_path : q'.IsPath := hp_is.of_cons.takeUntil hw_p'
            have hx_not_p' : x ∉ p'.support := by
              have hnd := hp_is.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            have hx_not_q' : x ∉ q'.support := fun hx =>
              hx_not_p' (SimpleGraph.Walk.support_takeUntil_subset_support p' hw_p' hx)
            have hq_path : (SimpleGraph.Walk.cons hxu q').IsPath :=
              SimpleGraph.Walk.IsPath.cons hq'_path hx_not_q'
            have hq_cyc : (SimpleGraph.Walk.cons hxw.symm (SimpleGraph.Walk.cons hxu q')).IsCycle := by
              rw [SimpleGraph.Walk.isCycle_def]
              refine ⟨?_, by simp, ?_⟩
              · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                refine ⟨?_, hq_path.isTrail.edges_nodup⟩
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
                refine ⟨?_, ?_⟩
                · rw [Sym2.eq_iff]
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hxw.ne h1.symm
                  · exact hwu h1
                · intro hin
                  have hx_in : x ∈ q'.support :=
                    SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap])
                  exact hx_not_q' hx_in
              · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact hq_path.support_nodup
            exact hT.isAcyclic _ hq_cyc
          have hcons_path : (SimpleGraph.Walk.cons hxw.symm (treePath hT x y)).IsPath :=
            SimpleGraph.Walk.IsPath.cons (treePath_isPath hT x y) hw_not_mem
          have heq := treePath_eq hT _ hcons_path
          have hlen : T.dist w y = T.dist x y + 1 := by
            rw [← treePath_length_eq_dist hT w y, ← heq, SimpleGraph.Walk.length_cons,
              treePath_length_eq_dist hT x y]
          have hle := hmx (w, y)
          dsimp only at hle
          omega
        · rintro rfl; exact hxu
      rw [hset, Finset.card_singleton]
  rcases hend_deg1 a b hab_ne (fun p => hmax p (Finset.mem_univ p)) with ⟨u, hua, ha1⟩
  rcases hend_deg1 b a hab_ne.symm (fun p => by
      rw [SimpleGraph.dist_comm (G := T) (u := b) (v := a)]
      exact hmax (p.1, p.2) (Finset.mem_univ _)) with ⟨v, hvb, hb1⟩
  by_cases hd2 : T.dist a b ≤ 2
  · left
    by_cases hd1 : T.dist a b = 1
    · -- diameter 1 => n = 2 and T.degree a = 1 = n - 1
      have hdeg_a : T.degree a = n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : T.neighborFinset a = Finset.univ.erase a := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · exact fun h => h.ne.symm
          · intro hwa
            have hle := hmax (a, w) (Finset.mem_univ _)
            dsimp only at hle
            have hpos : 0 < T.dist a w := by
              by_contra hc
              have h0 : T.dist a w = 0 := by omega
              exact hwa ((hT.connected.dist_eq_zero_iff).mp h0).symm
            exact (SimpleGraph.dist_eq_one_iff_adj).mp (by omega)
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
      exact isTree_iso_starG_of_deg (by omega) hT hdeg_a
    · -- diameter 2 => every vertex w ≠ u is adjacent to u, so T.degree u = n - 1
      have hd2_eq : T.dist a b = 2 := by omega
      have hdeg_u : T.degree u = n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : T.neighborFinset u = Finset.univ.erase u := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · exact fun h => h.ne.symm
          · intro hwu
            by_cases hwa : w = a
            · exact hwa ▸ hua
            · have hd_aw : T.dist a w = 1 + T.dist u w := dist_leaf_eq hT ha1 hua.symm hwa
              have hle := hmax (a, w) (Finset.mem_univ _)
              dsimp only at hle
              have hpos : 0 < T.dist u w := by
                by_contra hc
                have h0 : T.dist u w = 0 := by omega
                exact hwu ((hT.connected.dist_eq_zero_iff).mp h0).symm
              exact (SimpleGraph.dist_eq_one_iff_adj).mp (by omega)
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      exact isTree_iso_starG_of_deg (by omega) hT hdeg_u
  · right
    have hd3 : 3 ≤ T.dist a b := by omega
    have huv : u ≠ v := by
      rintro rfl
      have hle : T.dist a b ≤ 2 := by
        let w : T.Walk a b := SimpleGraph.Walk.cons hua.symm (SimpleGraph.Walk.cons hvb SimpleGraph.Walk.nil)
        have hdw : T.dist a b ≤ w.length := SimpleGraph.dist_le w
        simpa [w] using hdw
      omega
    have hav : a ≠ v := by
      rintro rfl
      let w : T.Walk a b := SimpleGraph.Walk.cons hvb SimpleGraph.Walk.nil
      have hdw : T.dist a b ≤ w.length := SimpleGraph.dist_le w
      simp [w] at hdw
      omega
    have hbu : b ≠ u := by
      rintro rfl
      let w : T.Walk a b := SimpleGraph.Walk.cons hua.symm SimpleGraph.Walk.nil
      have hdw : T.dist a b ≤ w.length := SimpleGraph.dist_le w
      simp [w] at hdw
      omega
    exact ⟨a, b, u, v, ha1, hua, hb1, hvb, huv, hab_ne, hav, hbu⟩

def reattachLeaf {α : Type*} [DecidableEq α] (T : SimpleGraph α) (b u : α) (hbu : b ≠ u) :
    SimpleGraph α where
  Adj x y := (x ≠ b ∧ y ≠ b ∧ T.Adj x y) ∨ (x = b ∧ y = u) ∨ (x = u ∧ y = b)
  symm := ⟨fun x y h => by
    rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hy, hx, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, hxx⟩ | ⟨rfl, hbu'⟩ | ⟨hbu', rfl⟩
    · exact T.ne_of_adj hxx rfl
    · exact hbu hbu'
    · exact hbu hbu'⟩

lemma reattachLeaf_adj {α : Type*} [DecidableEq α] (T : SimpleGraph α) (b u : α) (hbu : b ≠ u)
    (x y : α) :
    (reattachLeaf T b u hbu).Adj x y ↔
      (x ≠ b ∧ y ≠ b ∧ T.Adj x y) ∨ (x = b ∧ y = u) ∨ (x = u ∧ y = b) :=
  Iff.rfl

lemma reattachLeaf_isTree {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {b v u : α}
    (hb : T.degree b = 1) (hbv : T.Adj b v) (hbu : b ≠ u) :
    (reattachLeaf T b u hbu).IsTree := by
  let T' := reattachLeaf T b u hbu
  have hlift : ∀ {x y : α} (w : T.Walk x y), b ∉ w.support → T'.Walk x y := by
    intro x y w hw
    induction w with
    | nil => exact SimpleGraph.Walk.nil
    | @cons x1 x2 y h12 w' ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
      have hx2 : x2 ≠ b := fun h => hw.2 (h ▸ SimpleGraph.Walk.start_mem_support w')
      exact SimpleGraph.Walk.cons (Or.inl ⟨Ne.symm hw.1, hx2, h12⟩) (ih hw.2)
  have hbu' : T'.Adj b u := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hb_only : ∀ z, T'.Adj b z → z = u := by
    intro z h
    rcases h with ⟨hb', _, _⟩ | ⟨_, rfl⟩ | ⟨hbu', _⟩
    · exact absurd rfl hb'
    · rfl
    · exact absurd hbu' hbu
  have : Nonempty α := hT.isConnected.nonempty
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro x y
    have hto_u : ∀ z : α, T'.Reachable z u := by
      intro z
      by_cases hzb : z = b
      · subst hzb; exact ⟨SimpleGraph.Walk.cons hbu' SimpleGraph.Walk.nil⟩
      · exact ⟨hlift (treePath hT z u) (leaf_not_mem_treePath_internal hT hb hbv hzb hbu.symm)⟩
    exact (hto_u x).trans (hto_u y).symm
  · -- Acyclic: no cycle can visit b (since b has only neighbor u), so any cycle lifts to T
    intro x c hc
    have hb_not_c : b ∉ c.support := by
      intro hb_in
      -- Any trail cannot visit a degree-1 vertex b internally or as start=end of a non-nil walk
      have htrail_no_int : ∀ {y z : α} (w : T'.Walk y z), w.IsTrail → y ≠ b → z ≠ b → b ∉ w.support := by
        intro y z w hw hy hz
        induction w with
        | nil => simp [hy.symm]
        | @cons y1 y2 z hy12 w' ih =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
          refine ⟨hy.symm, ?_⟩
          by_cases hy2 : y2 = b
          · subst y2
            cases w' with
            | nil => exact absurd rfl hz
            | @cons _ y3 _ hy23 w'' =>
              have h1 : y1 = u := hb_only y1 hy12.symm
              have h3 : y3 = u := hb_only y3 hy23
              have hnd := hw.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              have heq_e : s(y1, b) = s(b, y3) := by rw [h1, h3, Sym2.eq_swap]
              exact absurd (Or.inl heq_e) hnd.1
          · exact ih hw.of_cons hy2 hz
      by_cases hxb : x = b
      · revert c hc hb_in
        rw [hxb]
        intro c hc _
        cases hce : c with
        | nil => exact hc.ne_nil hce
        | @cons _ z1 _ hz1 p1 =>
          cases p1 with
          | nil => exact absurd rfl hz1.ne
          | @cons _ z2 _ hz2 p2 =>
            have hz1_u : z1 = u := hb_only z1 hz1
            have hlast : ∀ {a e : α} (q : T'.Walk a e), ¬ q.Nil → ∃ wp, T'.Adj wp e ∧ s(wp, e) ∈ q.edges := by
              intro a e q hq
              induction q with
              | nil => exact absurd SimpleGraph.Walk.Nil.nil hq
              | @cons a1 a2 e ha12 q' ihq =>
                cases q' with
                | nil => exact ⟨a1, ha12, by simp⟩
                | cons ha23 q'' =>
                  rcases ihq (by simp) with ⟨wp, hwp, hmem⟩
                  exact ⟨wp, hwp, List.mem_cons_of_mem _ hmem⟩
            rcases hlast (SimpleGraph.Walk.cons hz2 p2) (by simp) with ⟨wp, hwp, hmem_e⟩
            have hwp_u : wp = u := hb_only wp hwp.symm
            have hnd := hc.isTrail.edges_nodup
            rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            have h1 : s(b, z1) = s(wp, b) := by rw [hz1_u, hwp_u, Sym2.eq_swap]
            exact hnd.1 (h1 ▸ hmem_e)
      · exact htrail_no_int c hc.isTrail hxb hxb hb_in
    -- Lift c back to T
    have hback : ∀ {a1 a2 : α} (w : T'.Walk a1 a2), b ∉ w.support →
        ∃ w0 : T.Walk a1 a2, w0.support = w.support ∧ w0.edges = w.edges := by
      intro a1 a2 w hw
      induction w with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons y1 y2 a2 hy12 w' ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
        have hy2 : y2 ≠ b := fun h => hw.2 (h ▸ SimpleGraph.Walk.start_mem_support w')
        have hT12 : T.Adj y1 y2 := by
          rcases hy12 with ⟨_, _, h⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact h
          · exact absurd rfl hw.1
          · exact absurd rfl hy2
        rcases ih hw.2 with ⟨w0', hs, he⟩
        exact ⟨SimpleGraph.Walk.cons hT12 w0', by simp [hs], by simp [he]⟩
    rcases hback c hb_not_c with ⟨c0, hs, he⟩
    have hc0 : c0.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, he]; exact hc.isTrail.edges_nodup
      · intro hnil
        have h1 : c0.edges = [] := by rw [hnil]; rfl
        rw [he] at h1
        exact hc.ne_nil (by cases c with | nil => rfl | cons _ _ => simp at h1)
      · rw [hs]; exact hc.support_nodup
    exact hT.isAcyclic c0 hc0

lemma reattachLeaf_dist_ne {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {b v u : α}
    (hb : T.degree b = 1) (hbv : T.Adj b v) (hbu : b ≠ u) {x y : α} (hxb : x ≠ b) (hyb : y ≠ b) :
    (reattachLeaf T b u hbu).dist x y = T.dist x y := by
  let T' := reattachLeaf T b u hbu
  have hT' : T'.IsTree := reattachLeaf_isTree hT hb hbv hbu
  have hlift : ∀ {a1 a2 : α} (w : T.Walk a1 a2), b ∉ w.support →
      ∃ w' : T'.Walk a1 a2, w'.length = w.length ∧ w'.support = w.support := by
    intro a1 a2 w hw
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | @cons y1 y2 a2 hy12 w' ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
      have hy2 : y2 ≠ b := fun h => hw.2 (h ▸ SimpleGraph.Walk.start_mem_support w')
      rcases ih hw.2 with ⟨w'', hl, hs⟩
      have hadj : T'.Adj y1 y2 := Or.inl ⟨Ne.symm hw.1, hy2, hy12⟩
      exact ⟨SimpleGraph.Walk.cons hadj w'', by simp [hl], by simp [hs]⟩
  rcases hlift (treePath hT x y) (leaf_not_mem_treePath_internal hT hb hbv hxb hyb) with ⟨w', hl, hs⟩
  have hw'_path : w'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hs]; exact (treePath_isPath hT x y).support_nodup
  have heq := treePath_eq hT' w' hw'_path
  rw [← treePath_length_eq_dist hT' x y, ← heq, hl, treePath_length_eq_dist hT x y]

lemma reattachLeaf_degree_self {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) (b u : α) (hbu : b ≠ u) [DecidableRel (reattachLeaf T b u hbu).Adj] :
    (reattachLeaf T b u hbu).degree b = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (reattachLeaf T b u hbu).neighborFinset b = {u} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, reattachLeaf_adj, Finset.mem_singleton]
    constructor
    · rintro (⟨hb', _, _⟩ | ⟨_, rfl⟩ | ⟨hbu', _⟩)
      · exact absurd rfl hb'
      · rfl
      · exact absurd hbu' hbu
    · rintro rfl; simp
  rw [hset, Finset.card_singleton]

lemma hom_reattach_pair {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {a b u v : α}
    (ha1 : T.degree a = 1) (hua : T.Adj u a) (hb1 : T.degree b = 1) (hvb : T.Adj v b)
    (huv : u ≠ v) (hab : a ≠ b) (hav : a ≠ v) (hbu : b ≠ u)
    (G : SimpleGraph β) [DecidableRel G.Adj] :
    2 * hom T G ≤ hom (reattachLeaf T b u hbu) G + hom (reattachLeaf T a v hav) G := by
  classical
  let S : Set α := {w | w ≠ a ∧ w ≠ b}
  let R := T.induce S
  have huS : u ∈ S := ⟨hua.ne, hbu.symm⟩
  have hvS : v ∈ S := ⟨hav.symm, hvb.ne⟩
  let hR (i j : β) : ℕ := Fintype.card {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨v, hvS⟩ = j}
  -- General leaf-pair count lemma for any graph H agreeing with T on S where a ~ u1, b ~ v1 are leaves
  have hcount : ∀ (H : SimpleGraph α) (u1 v1 : α) (hu1 : u1 ∈ S) (hv1 : v1 ∈ S),
      (∀ x y, x ∈ S → y ∈ S → (H.Adj x y ↔ T.Adj x y)) →
      (∀ z, H.Adj a z ↔ z = u1) → (∀ z, H.Adj b z ↔ z = v1) →
      hom H G = ∑ i : β, ∑ j : β,
        Fintype.card {f : R →g G // f ⟨u1, hu1⟩ = i ∧ f ⟨v1, hv1⟩ = j} * G.degree i * G.degree j := by
    intro H u1 v1 hu1 hv1 hS_eq ha_adj hb_adj
    have heq : (H →g G) ≃
        Σ p : β × β, {f : R →g G // f ⟨u1, hu1⟩ = p.1 ∧ f ⟨v1, hv1⟩ = p.2} ×
          G.neighborSet p.1 × G.neighborSet p.2 :=
      { toFun := fun f =>
          ⟨(f u1, f v1),
           ⟨{ toFun := fun x => f x.1
              map_rel' := fun {x y} hxy => f.map_rel ((hS_eq x.1 y.1 x.2 y.2).mpr hxy) },
            rfl, rfl⟩,
           ⟨f a, (SimpleGraph.mem_neighborSet G (f u1) (f a)).mpr (f.map_rel ((ha_adj u1).mpr rfl).symm)⟩,
           ⟨f b, (SimpleGraph.mem_neighborSet G (f v1) (f b)).mpr (f.map_rel ((hb_adj v1).mpr rfl).symm)⟩⟩
        invFun := fun ⟨(i, j), ⟨fR, hfu, hfv⟩, ⟨ya, hya⟩, ⟨yb, hyb⟩⟩ =>
          { toFun := fun w =>
              if hwa : w = a then ya
              else if hwb : w = b then yb
              else fR ⟨w, hwa, hwb⟩
            map_rel' := by
              intro x y hxy
              by_cases hxa : x = a
              · subst hxa
                have hyu : y = u1 := (ha_adj y).mp hxy
                subst hyu
                simp only [↓reduceDIte, hu1.1, hu1.2, hfu]
                exact ((SimpleGraph.mem_neighborSet G i ya).mp hya).symm
              · by_cases hxb : x = b
                · subst hxb
                  have hyv : y = v1 := (hb_adj y).mp hxy
                  subst hyv
                  simp only [hab.symm, ↓reduceDIte, hv1.1, hv1.2, hfv]
                  exact ((SimpleGraph.mem_neighborSet G j yb).mp hyb).symm
                · by_cases hya' : y = a
                  · subst hya'
                    have hxu : x = u1 := (ha_adj x).mp hxy.symm
                    subst hxu
                    simp only [hu1.1, hu1.2, ↓reduceDIte, hfu]
                    exact (SimpleGraph.mem_neighborSet G i ya).mp hya
                  · by_cases hyb' : y = b
                    · subst hyb'
                      have hxv : x = v1 := (hb_adj x).mp hxy.symm
                      subst hxv
                      simp only [hv1.1, hv1.2, hab.symm, ↓reduceDIte, hfv]
                      exact (SimpleGraph.mem_neighborSet G j yb).mp hyb
                    · simp only [hxa, hxb, hya', hyb', ↓reduceDIte]
                      exact fR.map_rel ((hS_eq x y ⟨hxa, hxb⟩ ⟨hya', hyb'⟩).mp hxy) }
        left_inv := fun f => by
          ext w
          by_cases hwa : w = a
          · simp [hwa]
          · by_cases hwb : w = b
            · subst hwb; simp [hab.symm]
            · simp [hwa, hwb]
        right_inv := fun ⟨⟨i, j⟩, ⟨fR, hfu, hfv⟩, ⟨ya, hya⟩, ⟨yb, hyb⟩⟩ => by
          have hpair :
              ((if hwa : u1 = a then ya else if hwb : u1 = b then yb else fR ⟨u1, hwa, hwb⟩),
               (if hwa : v1 = a then ya else if hwb : v1 = b then yb else fR ⟨v1, hwa, hwb⟩)) = (i, j) := by
            simp only [hu1.1, hu1.2, hv1.1, hv1.2, ↓reduceDIte, hfu, hfv]
          dsimp only
          have hsig : ∀ {p q : β × β}
              {xp : {f : R →g G // f ⟨u1, hu1⟩ = p.1 ∧ f ⟨v1, hv1⟩ = p.2} × G.neighborSet p.1 × G.neighborSet p.2}
              {xq : {f : R →g G // f ⟨u1, hu1⟩ = q.1 ∧ f ⟨v1, hv1⟩ = q.2} × G.neighborSet q.1 × G.neighborSet q.2},
              p = q → xp.1.1 = xq.1.1 → xp.2.1.1 = xq.2.1.1 → xp.2.2.1 = xq.2.2.1 →
              (⟨p, xp⟩ : Σ r : β × β, {f : R →g G // f ⟨u1, hu1⟩ = r.1 ∧ f ⟨v1, hv1⟩ = r.2} ×
                G.neighborSet r.1 × G.neighborSet r.2) = ⟨q, xq⟩ := by
            intro p q xp xq hp h1 h2 h3
            subst hp
            congr 1
            exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
          refine hsig hpair ?_ ?_ ?_
          · ext ⟨w, hwa, hwb⟩; simp [hwa, hwb]
          · simp
          · simp [hab.symm] }
    rw [hom, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have hdi : Fintype.card (G.neighborSet i) = G.degree i := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
    have hdj : Fintype.card (G.neighborSet j) = G.degree j := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
    rw [hdi, hdj]
  have ha_only : ∀ z, T.Adj a z ↔ z = u := by
    intro z
    have hcard : (T.neighborFinset a).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
    have hu_m : u ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a u).mpr hua.symm
    rw [hw, Finset.mem_singleton] at hu_m
    subst hu_m
    rw [← SimpleGraph.mem_neighborFinset, hw, Finset.mem_singleton]
  have hb_only : ∀ z, T.Adj b z ↔ z = v := by
    intro z
    have hcard : (T.neighborFinset b).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
    have hv_m : v ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset T b v).mpr hvb.symm
    rw [hw, Finset.mem_singleton] at hv_m
    subst hv_m
    rw [← SimpleGraph.mem_neighborFinset, hw, Finset.mem_singleton]
  have hT_eq : hom T G = ∑ i : β, ∑ j : β, hR i j * G.degree i * G.degree j :=
    hcount T u v huS hvS (fun _ _ _ _ => Iff.rfl) ha_only hb_only
  have hTB_eq : hom (reattachLeaf T b u hbu) G = ∑ i : β, ∑ j : β, hR i j * G.degree i * G.degree i := by
    have h1 := hcount (reattachLeaf T b u hbu) u u huS huS
      (fun x y hx hy => by simp [reattachLeaf, hx.2, hy.2])
      (fun z => by
        simp only [reattachLeaf, hab, ne_eq, not_false_eq_true, true_and, false_and, false_or]
        constructor
        · rintro (⟨_, haz⟩ | ⟨h1, _⟩)
          · exact (ha_only z).mp haz
          · exact absurd h1 hua.ne.symm
        · rintro rfl; exact Or.inl ⟨hbu.symm, hua.symm⟩)
      (fun z => by
        simp only [reattachLeaf, ne_eq, not_true_eq_false, false_and, true_and, false_or]
        exact ⟨fun h => h.elim id (fun h1 => absurd h1.1 hbu), fun h => Or.inl h⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_j : Fintype.card {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨u, huS⟩ = i} = ∑ j : β, hR i j := by
      have heq_f : {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨u, huS⟩ = i} ≃
          Σ j : β, {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨v, hvS⟩ = j} :=
        { toFun := fun ⟨f, hf, _⟩ => ⟨f ⟨v, hvS⟩, ⟨f, hf, rfl⟩⟩
          invFun := fun ⟨_, ⟨f, hf, _⟩⟩ => ⟨f, hf, hf⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨j, ⟨f, hf, hfv⟩⟩ => by subst hfv; rfl }
      rw [Fintype.card_congr heq_f, Fintype.card_sigma]
    have hzero : ∀ j : β, j ≠ i →
        Fintype.card {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨u, huS⟩ = j} = 0 := by
      intro j hji
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, h1, h2⟩ => hji (h2.symm.trans h1)⟩
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hzero j hji]) (fun h => absurd (Finset.mem_univ i) h)]
    rw [hsum_j, Finset.sum_mul, Finset.sum_mul]
  have hTC_eq : hom (reattachLeaf T a v hav) G = ∑ i : β, ∑ j : β, hR i j * G.degree j * G.degree j := by
    have h1 := hcount (reattachLeaf T a v hav) v v hvS hvS
      (fun x y hx hy => by simp [reattachLeaf, hx.1, hy.1])
      (fun z => by
        simp only [reattachLeaf, ne_eq, not_true_eq_false, false_and, true_and, false_or]
        exact ⟨fun h => h.elim id (fun h1 => absurd h1.1 hav), fun h => Or.inl h⟩)
      (fun z => by
        simp only [reattachLeaf, hab.symm, ne_eq, not_false_eq_true, true_and, false_and, false_or]
        constructor
        · rintro (⟨_, hbz⟩ | ⟨h1, _⟩)
          · exact (hb_only z).mp hbz
          · exact absurd h1 hvb.ne.symm
        · rintro rfl; exact Or.inl ⟨hav.symm, hvb.symm⟩)
    rw [h1]
    have hswap : ∑ j : β, ∑ i : β, hR i j * G.degree j * G.degree j =
        ∑ i : β, ∑ j : β, hR i j * G.degree j * G.degree j := Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsum_i : Fintype.card {f : R →g G // f ⟨v, hvS⟩ = j ∧ f ⟨v, hvS⟩ = j} = ∑ i : β, hR i j := by
      have heq_f : {f : R →g G // f ⟨v, hvS⟩ = j ∧ f ⟨v, hvS⟩ = j} ≃
          Σ i : β, {f : R →g G // f ⟨u, huS⟩ = i ∧ f ⟨v, hvS⟩ = j} :=
        { toFun := fun ⟨f, hf, _⟩ => ⟨f ⟨u, huS⟩, ⟨f, rfl, hf⟩⟩
          invFun := fun ⟨_, ⟨f, _, hf⟩⟩ => ⟨f, hf, hf⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨i, ⟨f, hfu, hf⟩⟩ => by subst hfu; rfl }
      rw [Fintype.card_congr heq_f, Fintype.card_sigma]
    have hzero : ∀ i : β, i ≠ j →
        Fintype.card {f : R →g G // f ⟨v, hvS⟩ = j ∧ f ⟨v, hvS⟩ = i} = 0 := by
      intro i hij
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, h1, h2⟩ => hij (h2.symm.trans h1)⟩
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hzero i hij]) (fun h => absurd (Finset.mem_univ j) h)]
    rw [hsum_i, Finset.sum_mul, Finset.sum_mul]
  rw [hT_eq, hTB_eq, hTC_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : 2 * (G.degree i * G.degree j) ≤ G.degree i * G.degree i + G.degree j * G.degree j := by
    zify; nlinarith [sq_nonneg ((G.degree i : ℤ) - G.degree j)]
  have := Nat.mul_le_mul_left (hR i j) hsq
  linarith

noncomputable def wiener {α : Type*} [Fintype α] (T : SimpleGraph α) : ℕ :=
  ∑ x : α, ∑ y : α, T.dist x y

lemma wiener_reattach_pair {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {a b u v : α}
    (ha1 : T.degree a = 1) (hua : T.Adj u a) (hb1 : T.degree b = 1) (hvb : T.Adj v b)
    (huv : u ≠ v) (hab : a ≠ b) (hav : a ≠ v) (hbu : b ≠ u) :
    wiener (reattachLeaf T b u hbu) + wiener (reattachLeaf T a v hav) < 2 * wiener T := by
  classical
  let TB := reattachLeaf T b u hbu
  let TC := reattachLeaf T a v hav
  have hTB : TB.IsTree := reattachLeaf_isTree hT hb1 hvb.symm hbu
  have hTC : TC.IsTree := reattachLeaf_isTree hT ha1 hua.symm hav
  have hTB_b1 : TB.degree b = 1 := reattachLeaf_degree_self T b u hbu
  have hTC_a1 : TC.degree a = 1 := reattachLeaf_degree_self T a v hav
  have hTB_bu : TB.Adj b u := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hTC_av : TC.Adj a v := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hTB_a1 : TB.degree a = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : TB.neighborFinset a = T.neighborFinset a := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, TB, reattachLeaf_adj, hab, ne_eq, not_false_eq_true,
        true_and, false_and, false_or]
      constructor
      · rintro (⟨_, haz⟩ | ⟨h1, _⟩)
        · exact haz
        · exact absurd h1 hua.ne.symm
      · intro haz
        have hzb : z ≠ b := by
          intro hzb
          subst z
          have hcard : (T.neighborFinset a).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
          rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
          have h1 : u ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a u).mpr hua.symm
          have h2 : b ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a b).mpr haz
          rw [hw, Finset.mem_singleton] at h1 h2
          exact hbu (h2.trans h1.symm)
        exact Or.inl ⟨hzb, haz⟩
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, ha1]
  have hTC_b1 : TC.degree b = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : TC.neighborFinset b = T.neighborFinset b := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, TC, reattachLeaf_adj, hab.symm, ne_eq, not_false_eq_true,
        true_and, false_and, false_or]
      constructor
      · rintro (⟨_, hbz⟩ | ⟨h1, _⟩)
        · exact hbz
        · exact absurd h1 hvb.ne.symm
      · intro hbz
        have hza : z ≠ a := by
          intro hza
          subst z
          have hcard : (T.neighborFinset b).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
          rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
          have h1 : v ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset T b v).mpr hvb.symm
          have h2 : a ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset T b a).mpr hbz
          rw [hw, Finset.mem_singleton] at h1 h2
          exact hav (h2.trans h1.symm)
        exact Or.inl ⟨hza, hbz⟩
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hb1]
  have hTB_au : TB.Adj a u := Or.inl ⟨hab, hbu.symm, hua.symm⟩
  have hTC_bv : TC.Adj b v := Or.inl ⟨hab.symm, hav.symm, hvb.symm⟩
  -- Split Finset.univ into {a, b} and R_fin = (univ.erase a).erase b
  let Rf : Finset α := (Finset.univ.erase a).erase b
  have hsplit : ∀ f : α → ℕ, ∑ x : α, f x = f a + f b + ∑ x ∈ Rf, f x := by
    intro f
    have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ hb_in, add_assoc]
  have hwiener_split : ∀ (H : SimpleGraph α),
      wiener H = H.dist a b + H.dist b a +
        (∑ y ∈ Rf, (H.dist a y + H.dist b y)) +
        (∑ x ∈ Rf, (H.dist x a + H.dist x b)) +
        ∑ x ∈ Rf, ∑ y ∈ Rf, H.dist x y := by
    intro H
    unfold wiener
    rw [hsplit (fun x => ∑ y : α, H.dist x y)]
    rw [hsplit (fun y => H.dist a y), hsplit (fun y => H.dist b y)]
    have hinner : ∑ x ∈ Rf, ∑ y : α, H.dist x y =
        ∑ x ∈ Rf, (H.dist x a + H.dist x b + ∑ y ∈ Rf, H.dist x y) :=
      Finset.sum_congr rfl fun x _ => hsplit (fun y => H.dist x y)
    rw [hinner, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [SimpleGraph.dist_self]
    omega
  rw [hwiener_split TB, hwiener_split TC, hwiener_split T]
  -- R × R equality
  have hRR_B : ∑ x ∈ Rf, ∑ y ∈ Rf, TB.dist x y = ∑ x ∈ Rf, ∑ y ∈ Rf, T.dist x y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
    exact reattachLeaf_dist_ne hT hb1 hvb.symm hbu hxb hyb
  have hRR_C : ∑ x ∈ Rf, ∑ y ∈ Rf, TC.dist x y = ∑ x ∈ Rf, ∑ y ∈ Rf, T.dist x y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    exact reattachLeaf_dist_ne hT ha1 hua.symm hav hxa hya
  -- {a, b} × R and R × {a, b} sums
  have habR : (∑ y ∈ Rf, (TB.dist a y + TB.dist b y)) + (∑ y ∈ Rf, (TC.dist a y + TC.dist b y)) =
      2 * ∑ y ∈ Rf, (T.dist a y + T.dist b y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have h1 : T.dist a y = 1 + T.dist u y := dist_leaf_eq hT ha1 hua.symm hya
    have h2 : T.dist b y = 1 + T.dist v y := dist_leaf_eq hT hb1 hvb.symm hyb
    have h3 : TB.dist a y = 1 + TB.dist u y := dist_leaf_eq hTB hTB_a1 hTB_au hya
    have h4 : TB.dist b y = 1 + TB.dist u y := dist_leaf_eq hTB hTB_b1 hTB_bu hyb
    have h5 : TC.dist a y = 1 + TC.dist v y := dist_leaf_eq hTC hTC_a1 hTC_av hya
    have h6 : TC.dist b y = 1 + TC.dist v y := dist_leaf_eq hTC hTC_b1 hTC_bv hyb
    have h7 : TB.dist u y = T.dist u y := reattachLeaf_dist_ne hT hb1 hvb.symm hbu hbu.symm hyb
    have h8 : TC.dist v y = T.dist v y := reattachLeaf_dist_ne hT ha1 hua.symm hav hav.symm hya
    omega
  have hRab : (∑ x ∈ Rf, (TB.dist x a + TB.dist x b)) + (∑ x ∈ Rf, (TC.dist x a + TC.dist x b)) =
      2 * ∑ x ∈ Rf, (T.dist x a + T.dist x b) := by
    have hs : ∀ H : SimpleGraph α, ∑ x ∈ Rf, (H.dist x a + H.dist x b) =
        ∑ y ∈ Rf, (H.dist a y + H.dist b y) :=
      fun H => Finset.sum_congr rfl fun x _ => by
        rw [SimpleGraph.dist_comm (G := H) (u := x) (v := a),
          SimpleGraph.dist_comm (G := H) (u := x) (v := b)]
    rw [hs TB, hs TC, hs T]; exact habR
  -- (a, b) pair strictly drops
  have hd_T_ab : T.dist a b = 2 + T.dist u v := by
    rw [dist_leaf_eq hT ha1 hua.symm hab.symm, SimpleGraph.dist_comm (G := T) (u := u) (v := b),
      dist_leaf_eq hT hb1 hvb.symm hbu.symm, SimpleGraph.dist_comm (G := T) (u := v) (v := u)]
    omega
  have hd_TB_ab : TB.dist a b = 2 := by
    rw [dist_leaf_eq hTB hTB_a1 hTB_au hab.symm, SimpleGraph.dist_comm (G := TB) (u := u) (v := b),
      dist_leaf_eq hTB hTB_b1 hTB_bu hbu.symm, SimpleGraph.dist_self]
  have hd_TC_ab : TC.dist a b = 2 := by
    rw [dist_leaf_eq hTC hTC_a1 hTC_av hab.symm, SimpleGraph.dist_comm (G := TC) (u := v) (v := b),
      dist_leaf_eq hTC hTC_b1 hTC_bv hvb.ne, SimpleGraph.dist_self]
  have huv_pos : 0 < T.dist u v := by
    by_contra hc
    have h0 : T.dist u v = 0 := by omega
    exact huv ((hT.connected.dist_eq_zero_iff).mp h0)
  rw [SimpleGraph.dist_comm (G := TB) (u := b) (v := a),
    SimpleGraph.dist_comm (G := TC) (u := b) (v := a),
    SimpleGraph.dist_comm (G := T) (u := b) (v := a),
    hRR_B, hRR_C, hd_TB_ab, hd_TC_ab, hd_T_ab]
  omega

lemma hom_le_hom_starG {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {β : Type*} [Fintype β] (G : SimpleGraph β) :
    hom T G ≤ hom (starG m) G := by
  classical
  by_cases hm2 : m < 2
  · have hm1 : m = 1 := by omega
    subst hm1
    have hdeg0 : T.degree ⟨0, by decide⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : T.neighborFinset ⟨0, by decide⟩ = ∅ := by
        ext x; fin_cases x; simp [SimpleGraph.mem_neighborFinset]
      simp [hsub]
    rcases isTree_iso_starG_of_deg (by decide) hT hdeg0 with ⟨e⟩
    exact le_of_eq (hom_congr e SimpleGraph.Iso.refl)
  · have hm2' : 2 ≤ m := by omega
    -- Take the tree T* on Fin m maximizing hom T* G, and among maximizers minimizing wiener T*
    let trees : Finset (SimpleGraph (Fin m)) := Finset.univ.filter SimpleGraph.IsTree
    have hT_mem : T ∈ trees := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
    rcases Finset.exists_max_image trees (fun H => hom H G) ⟨T, hT_mem⟩ with ⟨T0, hT0_m, hT0_max⟩
    let maxTrees := trees.filter fun H => hom H G = hom T0 G
    have hT0_mm : T0 ∈ maxTrees := Finset.mem_filter.mpr ⟨hT0_m, rfl⟩
    rcases Finset.exists_min_image maxTrees wiener ⟨T0, hT0_mm⟩ with ⟨Ts, hTs_mm, hTs_min⟩
    have hTs_tree : Ts.IsTree := (Finset.mem_filter.mp (Finset.mem_filter.mp hTs_mm).1).2
    have hTs_eq : hom Ts G = hom T0 G := (Finset.mem_filter.mp hTs_mm).2
    rcases exists_two_leaves_or_starG hm2' hTs_tree with hiso | ⟨a, b, u, v, ha1, hua, hb1, hvb, huv, hab, hav, hbu⟩
    · rcases hiso with ⟨e⟩
      calc hom T G ≤ hom T0 G := hT0_max T hT_mem
        _ = hom Ts G := hTs_eq.symm
        _ = hom (starG m) G := hom_congr e SimpleGraph.Iso.refl
    · exfalso
      let TB := reattachLeaf Ts b u hbu
      let TC := reattachLeaf Ts a v hav
      have hTB_tree : TB.IsTree := reattachLeaf_isTree hTs_tree hb1 hvb.symm hbu
      have hTC_tree : TC.IsTree := reattachLeaf_isTree hTs_tree ha1 hua.symm hav
      have hTB_le : hom TB G ≤ hom T0 G := hT0_max TB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTB_tree⟩)
      have hTC_le : hom TC G ≤ hom T0 G := hT0_max TC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTC_tree⟩)
      have h2le : 2 * hom Ts G ≤ hom TB G + hom TC G :=
        hom_reattach_pair hTs_tree ha1 hua hb1 hvb huv hab hav hbu G
      have hTB_eq : hom TB G = hom T0 G := by omega
      have hTC_eq : hom TC G = hom T0 G := by omega
      have hTB_mm : TB ∈ maxTrees :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTB_tree⟩, hTB_eq⟩
      have hTC_mm : TC ∈ maxTrees :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTC_tree⟩, hTC_eq⟩
      have hwB := hTs_min TB hTB_mm
      have hwC := hTs_min TC hTC_mm
      have hw_lt : wiener TB + wiener TC < 2 * wiener Ts :=
        wiener_reattach_pair hTs_tree ha1 hua hb1 hvb huv hab hav hbu
      omega

lemma nat_bernoulli_add_one (k : ℕ) (hk : 1 ≤ k) : 2 * k ^ k ≤ (k + 1) ^ k := by
  have aux : ∀ m : ℕ, k ^ m + m * k ^ (m - 1) ≤ (k + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : (k + 1) ^ (m' + 2) = (k + 1) ^ (m' + 1) * (k + 1) := by ring
        rw [h1]
        have h2 := Nat.mul_le_mul_right (k + 1) ih
        have hpow : k ^ (m' + 1) = k ^ m' * k := by ring
        have hpow2 : k ^ (m' + 1 + 1) = k ^ (m' + 1) * k := by ring
        simp only [Nat.add_sub_cancel] at h2 ⊢
        have hexp : (k ^ (m' + 1) + (m' + 1) * k ^ m') * (k + 1) =
            k ^ (m' + 1 + 1) + (m' + 1 + 1) * k ^ (m' + 1) + (m' + 1) * k ^ m' := by
          have hm : (m' + 1) * k ^ m' * k = (m' + 1) * k ^ (m' + 1) := by rw [hpow]; ring
          linarith
        omega
  have := aux k
  have hkpow : k * k ^ (k - 1) = k ^ k := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  omega

lemma hom_self_le_starG {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    hom T T ≤ hom (starG n) (starG n) := by
  classical
  have hn1 : 1 ≤ n := by
    rcases hT.connected.nonempty with ⟨x⟩
    have := x.isLt
    omega
  by_cases hn2 : n < 2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hdeg0 : T.degree ⟨0, by decide⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : T.neighborFinset ⟨0, by decide⟩ = ∅ := by
        ext x; fin_cases x; simp [SimpleGraph.mem_neighborFinset]
      simp [hsub]
    rcases isTree_iso_starG_of_deg (by decide) hT hdeg0 with ⟨e⟩
    exact le_of_eq (hom_congr e e)
  · have hn2' : 2 ≤ n := by omega
    by_cases hstar : ∃ c : Fin n, T.degree c = n - 1
    · rcases hstar with ⟨c, hc⟩
      rcases isTree_iso_starG_of_deg hn1 hT hc with ⟨e⟩
      exact le_of_eq (hom_congr e e)
    · push Not at hstar
      have hdeg_le : ∀ x : Fin n, T.degree x ≤ n - 2 := by
        intro x
        have hlt : T.degree x < n := by
          have := T.degree_lt_card_verts x
          simpa using this
        have hne := hstar x
        omega
      have hn3 : 3 ≤ n := by
        by_contra hc
        have hn_eq : n = 2 := by omega
        subst hn_eq
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
        have hedge := hT.card_edgeFinset
        simp only [Fintype.card_fin] at hedge
        have h0 := hdeg_le 0
        have h1 := hdeg_le 1
        rw [Fin.sum_univ_two] at hsum
        omega
      have hsum_deg : ∑ x : Fin n, T.degree x = 2 * (n - 1) := by
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
        have hedge := hT.card_edgeFinset
        simp only [Fintype.card_fin] at hedge
        omega
      calc hom T T ≤ hom (starG n) T := hom_le_hom_starG hn1 hT T
        _ = ∑ x : Fin n, (T.degree x) ^ (n - 1) := hom_starG_eq hn1 T
        _ ≤ ∑ x : Fin n, T.degree x * (n - 2) ^ (n - 2) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hpow : (T.degree x) ^ (n - 1) = T.degree x * (T.degree x) ^ (n - 2) := by
                have heq : n - 1 = (n - 2) + 1 := by omega
                rw [heq, pow_succ']
              rw [hpow]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hdeg_le x) _)
        _ = (∑ x : Fin n, T.degree x) * (n - 2) ^ (n - 2) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (n - 1) * (n - 2) ^ (n - 2) := by rw [hsum_deg]
        _ ≤ (n - 1) ^ (n - 1) := by
              have hb := nat_bernoulli_add_one (n - 2) (by omega)
              have heq1 : (n - 2) + 1 = n - 1 := by omega
              rw [heq1] at hb
              have hmul := Nat.mul_le_mul_left (n - 1) hb
              have hpow : (n - 1) * (n - 1) ^ (n - 2) = (n - 1) ^ (n - 1) := by
                rw [← pow_succ', heq1]
              rw [hpow] at hmul
              linarith
        _ ≤ (n - 1) ^ (n - 1) + (n - 1) := Nat.le_add_right _ _
        _ = hom (starG n) (starG n) := (hom_starG_self hn2').symm

/-! ### Module C: `hom (pathG n) (pathG n) ≤ hom T (pathG n)` -/

def RTree.chain : ℕ → RTree
  | 0 => .node []
  | k + 1 => .node [RTree.chain k]

lemma RTree.chain_size (k : ℕ) : (RTree.chain k).size = k + 1 := by
  induction k with
  | zero => simp [RTree.chain, RTree.size]
  | succ k ih => simp [RTree.chain, RTree.size, ih]; omega

def adjOp {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (v : β → ℕ) (x : β) : ℕ :=
  ∑ y ∈ G.neighborFinset x, v y

lemma RTree.homVec_chain {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (k : ℕ) : (RTree.chain k).homVec G = (adjOp G)^[k] (fun _ => 1) := by
  induction k with
  | zero =>
    funext x; simp [RTree.chain, RTree.homVec]
  | succ k ih =>
    funext x
    rw [Function.iterate_succ_apply']
    simp only [RTree.chain, RTree.homVec, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ih, adjOp]

lemma homRoot_pathG_zero {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (k : ℕ) (x : β) :
    homRoot (pathG (k + 1)) ⟨0, Nat.succ_pos k⟩ G x = (RTree.chain k).homVec G x := by
  classical
  induction k generalizing x with
  | zero =>
    rw [RTree.chain, RTree.homVec_leaf, homRoot]
    have huniq : Unique {f : pathG 1 →g G // f ⟨0, by decide⟩ = x} :=
      { default := ⟨{ toFun := fun _ => x
                      map_rel' := by
                        intro a b hab
                        fin_cases a; fin_cases b
                        exact absurd hab ((pathG 1).loopless.irrefl _) }, rfl⟩
        uniq := fun f => by
          apply Subtype.ext; ext i; fin_cases i; exact f.2 }
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  | succ k ih =>
    have h01 : (pathG (k + 2)).Adj ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ := by
      simp [pathG, SimpleGraph.pathGraph_adj]
    let heq : {f : pathG (k + 2) →g G // f ⟨0, Nat.succ_pos _⟩ = x} ≃
        Σ y : G.neighborFinset x, {g : pathG (k + 1) →g G // g ⟨0, Nat.succ_pos _⟩ = y.1} :=
      { toFun := fun f =>
          ⟨⟨f.1 ⟨1, by omega⟩, (SimpleGraph.mem_neighborFinset G x _).mpr (by
              have := f.1.map_rel h01; rwa [f.2] at this)⟩,
           ⟨{ toFun := fun i => f.1 ⟨i.val + 1, by omega⟩
              map_rel' := by
                intro a b hab
                apply f.1.map_rel
                simp only [pathG, SimpleGraph.pathGraph_adj] at hab ⊢
                omega }, rfl⟩⟩
        invFun := fun ⟨y, g⟩ =>
          ⟨{ toFun := fun i =>
               if hi : i.val = 0 then x else g.1 ⟨i.val - 1, by omega⟩
             map_rel' := by
               intro a b hab
               simp only [pathG, SimpleGraph.pathGraph_adj] at hab
               by_cases ha : a.val = 0
               · have hb : b.val = 1 := by omega
                 have hb0 : b.val ≠ 0 := by omega
                 simp only [ha, hb0, ↓reduceDIte]
                 have heqb : (⟨b.val - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos _⟩ :=
                   Fin.ext (by simp only [Fin.val_mk]; omega)
                 rw [heqb, g.2]
                 exact (SimpleGraph.mem_neighborFinset G x y.1).mp y.2
               · by_cases hb : b.val = 0
                 · have ha1 : a.val = 1 := by omega
                   simp only [ha, hb, ↓reduceDIte]
                   have heqa : (⟨a.val - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos _⟩ :=
                     Fin.ext (by simp only [Fin.val_mk]; omega)
                   rw [heqa, g.2]
                   exact ((SimpleGraph.mem_neighborFinset G x y.1).mp y.2).symm
                 · simp only [ha, hb, ↓reduceDIte]
                   apply g.1.map_rel
                   simp only [pathG, SimpleGraph.pathGraph_adj]
                   omega }, by simp⟩
        left_inv := fun f => by
          apply Subtype.ext; ext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi
            subst hi0
            change (if hi' : (0 : ℕ) = 0 then x else f.1 ⟨0 - 1 + 1, by omega⟩) = f.1 ⟨0, Nat.succ_pos _⟩
            rw [dif_pos rfl, f.2]
          · change (if hi' : i.val = 0 then x else f.1 ⟨i.val - 1 + 1, _⟩) = f.1 i
            rw [dif_neg hi]
            exact congrArg f.1 (Fin.ext (by simp only [Fin.val_mk]; omega))
        right_inv := fun ⟨y, g⟩ => by
          have h1 : (if hi : (⟨1, by omega⟩ : Fin (k + 2)).val = 0 then x else g.1 ⟨0, Nat.succ_pos _⟩) = y.1 := by
            simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceDIte]; exact g.2
          refine sigma_sub_ext (q := fun h : pathG (k + 1) →g G => h ⟨0, Nat.succ_pos _⟩)
            (Subtype.ext h1) ?_
          ext i
          simp }
    rw [homRoot, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [Finset.sum_coe_sort (G.neighborFinset x)
      (fun y => Fintype.card {g : pathG (k + 1) →g G // g ⟨0, Nat.succ_pos _⟩ = y})]
    simp only [RTree.chain, RTree.homVec, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← ih y, homRoot, Nat.card_eq_fintype_card]

lemma hom_pathG_eq_rtree_chain {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (k : ℕ) : hom (pathG (k + 1)) G = (RTree.chain k).hom G := by
  rw [hom_eq_sum_homRoot (pathG (k + 1)) ⟨0, Nat.succ_pos k⟩ G, RTree.hom]
  exact Finset.sum_congr rfl fun x _ => homRoot_pathG_zero G k x

instance pathG_decidableRel (N : ℕ) : DecidableRel (pathG N).Adj :=
  fun x y => decidable_of_iff (x.val + 1 = y.val ∨ y.val + 1 = x.val) (SimpleGraph.pathGraph_adj).symm

def pathAdj (N : ℕ) (v : Fin N → ℕ) : Fin N → ℕ := adjOp (pathG N) v

def IsSym (N : ℕ) (v : Fin N → ℕ) : Prop :=
  ∀ i : Fin N, v ⟨N - 1 - i.val, by omega⟩ = v i

def SymUnimodal (k : ℕ) (v : Fin (2 * k) → ℕ) : Prop :=
  IsSym (2 * k) v ∧ ∀ i j : Fin (2 * k), i.val ≤ j.val → j.val < k → v i ≤ v j

def halfSum (k : ℕ) (v : Fin (2 * k) → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => r ≤ i.val ∧ i.val < k), v i

def midSum (k : ℕ) (v : Fin (2 * k) → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => r ≤ i.val ∧ i.val < 2 * k - r), v i

def Dom (k : ℕ) (u v : Fin (2 * k) → ℕ) : Prop :=
  ∀ r : ℕ, r < k → halfSum k u r ≤ halfSum k v r

lemma Dom.refl (k : ℕ) (u : Fin (2 * k) → ℕ) : Dom k u u := fun _ _ => le_rfl

lemma Dom.trans {k : ℕ} {u v w : Fin (2 * k) → ℕ} (h1 : Dom k u v) (h2 : Dom k v w) :
    Dom k u w := fun r hr => (h1 r hr).trans (h2 r hr)

lemma pathAdj_apply {N : ℕ} (v : Fin N → ℕ) (i : Fin N) :
    pathAdj N v i =
      (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
      (if h1 : i.val + 1 < N then v ⟨i.val + 1, h1⟩ else 0) := by
  classical
  unfold pathAdj adjOp
  have hmem : ∀ j : Fin N, j ∈ (pathG N).neighborFinset i ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro j
    simp only [SimpleGraph.mem_neighborFinset, pathG, SimpleGraph.pathGraph_adj]
  by_cases h0 : 0 < i.val
  · by_cases h1 : i.val + 1 < N
    · have hset : (pathG N).neighborFinset i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h1⟩} := by
        ext j; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.sum_pair, dif_pos h0, dif_pos h1]
      intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega
    · have hset : (pathG N).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
        ext j; rw [hmem]; simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton, dif_pos h0, dif_neg h1, add_zero]
  · by_cases h1 : i.val + 1 < N
    · have hset : (pathG N).neighborFinset i = {⟨i.val + 1, h1⟩} := by
        ext j; rw [hmem]; simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton, dif_neg h0, dif_pos h1, zero_add]
    · have hset : (pathG N).neighborFinset i = ∅ := by
        ext j; rw [hmem]; simp only [Finset.notMem_empty, iff_false]; omega
      rw [hset, Finset.sum_empty, dif_neg h0, dif_neg h1, add_zero]

lemma isSym_pathAdj {N : ℕ} {v : Fin N → ℕ} (hv : IsSym N v) : IsSym N (pathAdj N v) := by
  intro i
  have hi := i.isLt
  rw [pathAdj_apply, pathAdj_apply]
  simp only [Fin.val_mk]
  have h1 : (if h0 : 0 < N - 1 - i.val then v ⟨N - 1 - i.val - 1, by omega⟩ else 0) =
      (if h1 : i.val + 1 < N then v ⟨i.val + 1, h1⟩ else 0) := by
    by_cases h : i.val + 1 < N
    · have h' : 0 < N - 1 - i.val := by omega
      rw [dif_pos h', dif_pos h]
      have heq : (⟨N - 1 - i.val - 1, by omega⟩ : Fin N) = ⟨N - 1 - (i.val + 1), by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [heq]; exact hv ⟨i.val + 1, h⟩
    · have h' : ¬ 0 < N - 1 - i.val := by omega
      rw [dif_neg h', dif_neg h]
  have h2 : (if h1 : N - 1 - i.val + 1 < N then v ⟨N - 1 - i.val + 1, by omega⟩ else 0) =
      (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
    by_cases h : 0 < i.val
    · have h' : N - 1 - i.val + 1 < N := by omega
      rw [dif_pos h', dif_pos h]
      have heq : (⟨N - 1 - i.val + 1, by omega⟩ : Fin N) = ⟨N - 1 - (i.val - 1), by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [heq]; exact hv ⟨i.val - 1, by omega⟩
    · have h' : ¬ N - 1 - i.val + 1 < N := by omega
      rw [dif_neg h', dif_neg h]
  rw [h1, h2, add_comm]

lemma symUnimodal_const_one (k : ℕ) : SymUnimodal k (fun _ => 1) :=
  ⟨fun _ => rfl, fun _ _ _ _ => le_rfl⟩

lemma symUnimodal_mul {k : ℕ} {u v : Fin (2 * k) → ℕ}
    (hu : SymUnimodal k u) (hv : SymUnimodal k v) :
    SymUnimodal k (fun i => u i * v i) :=
  ⟨fun i => by dsimp only; rw [hu.1 i, hv.1 i],
   fun i j hij hj => Nat.mul_le_mul (hu.2 i j hij hj) (hv.2 i j hij hj)⟩

lemma symUnimodal_pathAdj {k : ℕ} {v : Fin (2 * k) → ℕ} (hv : SymUnimodal k v) :
    SymUnimodal k (pathAdj (2 * k) v) := by
  refine ⟨isSym_pathAdj hv.1, fun i j hij hj => ?_⟩
  rw [pathAdj_apply, pathAdj_apply]
  have hi_lt : i.val < k := lt_of_le_of_lt hij hj
  have hi1 : i.val + 1 < 2 * k := by omega
  have hj1 : j.val + 1 < 2 * k := by omega
  rw [dif_pos hi1, dif_pos hj1]
  have hsecond : v ⟨i.val + 1, hi1⟩ ≤ v ⟨j.val + 1, hj1⟩ := by
    by_cases hjk : j.val + 1 < k
    · exact hv.2 ⟨i.val + 1, hi1⟩ ⟨j.val + 1, hj1⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
    · have hj_eq : j.val = k - 1 := by omega
      have hsym_j : v ⟨j.val + 1, hj1⟩ = v j := by
        have heq : (⟨j.val + 1, hj1⟩ : Fin (2 * k)) = ⟨2 * k - 1 - j.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [heq]; exact hv.1 j
      rw [hsym_j]
      by_cases hik : i.val + 1 < k
      · exact hv.2 ⟨i.val + 1, hi1⟩ j (by simp only [Fin.val_mk]; omega) hj
      · have hi_eq : i.val = k - 1 := by omega
        have hij_eq : i = j := Fin.ext (by omega)
        subst hij_eq
        exact le_of_eq hsym_j
  have hfirst : (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) ≤
      (if h0 : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) := by
    by_cases h0i : 0 < i.val
    · have h0j : 0 < j.val := by omega
      rw [dif_pos h0i, dif_pos h0j]
      exact hv.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
        (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
    · rw [dif_neg h0i]; exact Nat.zero_le _
  exact Nat.add_le_add hfirst hsecond

lemma symUnimodal_rtree_homVec (k : ℕ) (t : RTree) :
    SymUnimodal k (t.homVec (pathG (2 * k))) := by
  match t with
  | .node cs =>
    have hrec : ∀ c ∈ cs, SymUnimodal k (pathAdj (2 * k) (c.homVec (pathG (2 * k)))) :=
      fun c _ => symUnimodal_pathAdj (symUnimodal_rtree_homVec k c)
    have hprod : ∀ (l : List RTree),
        (∀ c ∈ l, SymUnimodal k (pathAdj (2 * k) (c.homVec (pathG (2 * k))))) →
        SymUnimodal k (fun x => (l.map fun c => pathAdj (2 * k) (c.homVec (pathG (2 * k))) x).prod) := by
      intro l hl
      induction l with
      | nil => simpa using symUnimodal_const_one k
      | cons c l' ih =>
        simp only [List.map_cons, List.prod_cons]
        exact symUnimodal_mul (hl c List.mem_cons_self)
          (ih fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))
    have heq : (RTree.node cs).homVec (pathG (2 * k)) =
        fun x => (cs.map fun c => pathAdj (2 * k) (c.homVec (pathG (2 * k))) x).prod := by
      funext x; rw [RTree.homVec_node]; rfl
    rw [heq]
    exact hprod cs hrec

lemma halfSum_eq_sum_Ico (k : ℕ) (v : Fin (2 * k) → ℕ) (r : ℕ) :
    halfSum k v r = ∑ j ∈ Finset.Ico r k, if hj : j < 2 * k then v ⟨j, hj⟩ else 0 := by
  unfold halfSum
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Ico.mpr hi
  · intro i1 _ i2 _ h; exact Fin.ext h
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, hj.2⟩, rfl⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [dif_pos i.isLt]

lemma midSum_eq_two_mul_halfSum {k : ℕ} {v : Fin (2 * k) → ℕ} (hv : IsSym (2 * k) v)
    {r : ℕ} (hr : r < k) : midSum k v r = 2 * halfSum k v r := by
  unfold midSum halfSum
  let S1 := Finset.univ.filter (fun i : Fin (2 * k) => r ≤ i.val ∧ i.val < k)
  let S2 := Finset.univ.filter (fun i : Fin (2 * k) => k ≤ i.val ∧ i.val < 2 * k - r)
  have hunion : Finset.univ.filter (fun i : Fin (2 * k) => r ≤ i.val ∧ i.val < 2 * k - r) = S1 ∪ S2 := by
    ext i
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hS2 : ∑ i ∈ S2, v i = ∑ i ∈ S1, v i := by
    refine Finset.sum_bij (fun i _ => ⟨2 * k - 1 - i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 h
      have hval := congrArg Fin.val h
      simp only at hval
      apply Fin.ext; omega
    · intro j hj
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨⟨2 * k - 1 - j.val, by omega⟩, ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩,
        Fin.ext (by simp only [Fin.val_mk]; omega)⟩
    · intro i _
      exact (hv i).symm
  rw [hunion, Finset.sum_union hdisj, hS2, ← two_mul]

lemma halfSum_pathAdj_formula {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k) → ℕ} (hv : IsSym (2 * k) v)
    {r : ℕ} (hr : r < k) :
    halfSum k (pathAdj (2 * k) v) r =
      if k = 1 then halfSum k v 0
      else if r = 0 then halfSum k v 0 + halfSum k v 1
      else if r + 1 = k then halfSum k v (k - 2)
      else halfSum k v (r - 1) + halfSum k v (r + 1) := by
  let f : ℕ → ℕ := fun j => if hj : j < 2 * k then v ⟨j, hj⟩ else 0
  have hhalf_f : ∀ m, halfSum k v m = ∑ j ∈ Finset.Ico m k, f j := fun m => halfSum_eq_sum_Ico k v m
  have hfk : f k = f (k - 1) := by
    simp only [f, dif_pos (show k < 2 * k by omega), dif_pos (show k - 1 < 2 * k by omega)]
    have heq : (⟨k, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1 - (k - 1), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [heq]; exact hv ⟨k - 1, by omega⟩
  rw [halfSum_eq_sum_Ico]
  have hLHS : (∑ j ∈ Finset.Ico r k, if hj : j < 2 * k then pathAdj (2 * k) v ⟨j, hj⟩ else 0) =
      (∑ j ∈ Finset.Ico r k, if 0 < j then f (j - 1) else 0) +
      (∑ j ∈ Finset.Ico r k, f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [dif_pos (show j < 2 * k by omega), pathAdj_apply,
      dif_pos (show j + 1 < 2 * k by omega)]
    simp only [Fin.val_mk, f, dif_pos (show j + 1 < 2 * k by omega)]
    by_cases h0 : 0 < j
    · rw [dif_pos h0, if_pos h0, dif_pos (show j - 1 < 2 * k by omega)]
    · rw [dif_neg h0, if_neg h0]
  rw [hLHS]
  have hsum2 : (∑ j ∈ Finset.Ico r k, f (j + 1)) = f (k - 1) + halfSum k v (r + 1) := by
    have hshift : (∑ j ∈ Finset.Ico r k, f (j + 1)) = ∑ m ∈ Finset.Ico (r + 1) (k + 1), f m := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    rw [hshift, Finset.sum_Ico_succ_top (by omega), hfk, add_comm, hhalf_f (r + 1)]
  split_ifs with hk1 hr0 hrk
  · subst hk1
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hIco : Finset.Ico 0 1 = {0} := by ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hhalf_f 0, hIco, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      if_neg (by omega), zero_add]
    exact hfk
  · subst hr0
    have hk2 : 2 ≤ k := by omega
    have hsum1 : (∑ j ∈ Finset.Ico 0 k, if 0 < j then f (j - 1) else 0) =
        ∑ m ∈ Finset.Ico 0 (k - 1), f m := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), if_neg (by omega), zero_add]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [if_pos (by omega)]
    rw [hsum1, hsum2, hhalf_f 0]
    have hsplit : ∑ m ∈ Finset.Ico 0 k, f m = (∑ m ∈ Finset.Ico 0 (k - 1), f m) + f (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      exact Finset.sum_Ico_succ_top (by omega) f
    rw [hsplit]; simp only [zero_add]; omega
  · have hk2 : 2 ≤ k := by omega
    have hr_eq : r = k - 1 := by omega
    subst hr_eq
    have hIco : Finset.Ico (k - 1) k = {k - 1} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hIco2 : Finset.Ico (k - 2) k = {k - 2, k - 1} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton, Finset.sum_singleton, if_pos (by omega), hhalf_f (k - 2),
      hIco2, Finset.sum_pair (by omega)]
    have h1 : k - 1 - 1 = k - 2 := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2, hfk]
  · have hr_pos : 0 < r := by omega
    have hsum1 : (∑ j ∈ Finset.Ico r k, if 0 < j then f (j - 1) else 0) =
        ∑ m ∈ Finset.Ico (r - 1) (k - 1), f m := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [if_pos (by omega)]
    rw [hsum1, hsum2, hhalf_f (r - 1)]
    have hsplit : ∑ m ∈ Finset.Ico (r - 1) k, f m =
        (∑ m ∈ Finset.Ico (r - 1) (k - 1), f m) + f (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      exact Finset.sum_Ico_succ_top (by omega) f
    rw [hsplit]; omega

lemma dom_pathAdj {k : ℕ} (hk : 1 ≤ k) {u v : Fin (2 * k) → ℕ}
    (hu : IsSym (2 * k) u) (hv : IsSym (2 * k) v) (hdom : Dom k u v) :
    Dom k (pathAdj (2 * k) u) (pathAdj (2 * k) v) := by
  intro r hr
  rw [halfSum_pathAdj_formula hk hu hr, halfSum_pathAdj_formula hk hv hr]
  split_ifs with hk1 hr0 hrk
  · exact hdom 0 (by omega)
  · exact Nat.add_le_add (hdom 0 (by omega)) (hdom 1 (by omega))
  · exact hdom (k - 2) (by omega)
  · exact Nat.add_le_add (hdom (r - 1) (by omega)) (hdom (r + 1) (by omega))

lemma abel_sum_Ico (r k : ℕ) (hr : r ≤ k) (d c : ℕ → ℤ) :
    (∑ i ∈ Finset.Ico r k, d i * c i) =
      c r * (∑ i ∈ Finset.Ico r k, d i) +
      ∑ j ∈ Finset.Ico (r + 1) k, (c j - c (j - 1)) * (∑ i ∈ Finset.Ico j k, d i) := by
  induction k, hr using Nat.le_induction with
  | base => simp
  | succ m hrm ih =>
    rw [Finset.sum_Ico_succ_top hrm, ih]
    by_cases hrm_eq : r = m
    · subst hrm_eq
      simp
      ring
    · have hr1m : r + 1 ≤ m := by omega
      have h1 : ∑ i ∈ Finset.Ico r (m + 1), d i = (∑ i ∈ Finset.Ico r m, d i) + d m :=
        Finset.sum_Ico_succ_top hrm d
      have h2 : ∑ j ∈ Finset.Ico (r + 1) (m + 1), (c j - c (j - 1)) * (∑ i ∈ Finset.Ico j (m + 1), d i) =
          (∑ j ∈ Finset.Ico (r + 1) m, (c j - c (j - 1)) * (∑ i ∈ Finset.Ico j m, d i)) +
          (∑ j ∈ Finset.Ico (r + 1) m, (c j - c (j - 1)) * d m) +
          (c m - c (m - 1)) * d m := by
        rw [Finset.sum_Ico_succ_top hr1m]
        have hlast : ∑ i ∈ Finset.Ico m (m + 1), d i = d m := by simp
        rw [hlast]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [Finset.sum_Ico_succ_top (by omega), mul_add]
      have htele : (∑ j ∈ Finset.Ico (r + 1) m, (c j - c (j - 1))) + (c m - c (m - 1)) = c m - c r := by
        have hjoin : (∑ j ∈ Finset.Ico (r + 1) m, (c j - c (j - 1))) + (c m - c (m - 1)) =
            ∑ j ∈ Finset.Ico (r + 1) (m + 1), (c j - c (j - 1)) :=
          (Finset.sum_Ico_succ_top hr1m (fun j => c j - c (j - 1))).symm
        rw [hjoin]
        have hshift : ∑ j ∈ Finset.Ico (r + 1) (m + 1), (c j - c (j - 1)) =
            ∑ t ∈ Finset.Ico r m, (c (t + 1) - c t) := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro t ht; rw [Finset.mem_Ico] at ht
            exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Ico] at hj
            have : j - 1 + 1 = j := by omega
            rw [this]
        rw [hshift, Finset.sum_Ico_sub (f := c) hrm]
      have hmul : (∑ j ∈ Finset.Ico (r + 1) m, (c j - c (j - 1)) * d m) + (c m - c (m - 1)) * d m =
          (c m - c r) * d m := by
        rw [← Finset.sum_mul, ← add_mul, htele]
      rw [h1, h2]
      linarith

lemma dom_mul_symUnimodal {k : ℕ} {a b c : Fin (2 * k) → ℕ}
    (hc : SymUnimodal k c) (hdom : Dom k a b) :
    Dom k (fun i => a i * c i) (fun i => b i * c i) := by
  intro r hr
  let aZ : ℕ → ℤ := fun i => if hi : i < 2 * k then (a ⟨i, hi⟩ : ℤ) else 0
  let bZ : ℕ → ℤ := fun i => if hi : i < 2 * k then (b ⟨i, hi⟩ : ℤ) else 0
  let cZ : ℕ → ℤ := fun i => if hi : i < 2 * k then (c ⟨i, hi⟩ : ℤ) else 0
  let d : ℕ → ℤ := fun i => bZ i - aZ i
  have hcast_half : ∀ (v : Fin (2 * k) → ℕ) (m : ℕ),
      (halfSum k v m : ℤ) = ∑ i ∈ Finset.Ico m k, if hi : i < 2 * k then (v ⟨i, hi⟩ : ℤ) else 0 := by
    intro v m
    rw [halfSum_eq_sum_Ico, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hL : (halfSum k (fun i => a i * c i) r : ℤ) = ∑ i ∈ Finset.Ico r k, aZ i * cZ i := by
    rw [hcast_half]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    simp only [aZ, cZ, dif_pos (show i < 2 * k by omega), Nat.cast_mul]
  have hR : (halfSum k (fun i => b i * c i) r : ℤ) = ∑ i ∈ Finset.Ico r k, bZ i * cZ i := by
    rw [hcast_half]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    simp only [bZ, cZ, dif_pos (show i < 2 * k by omega), Nat.cast_mul]
  suffices hnonneg : 0 ≤ ∑ i ∈ Finset.Ico r k, d i * cZ i by
    have hdiff : (halfSum k (fun i => b i * c i) r : ℤ) - (halfSum k (fun i => a i * c i) r : ℤ) =
        ∑ i ∈ Finset.Ico r k, d i * cZ i := by
      rw [hR, hL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [d]; ring
    have hZ : (halfSum k (fun i => a i * c i) r : ℤ) ≤ (halfSum k (fun i => b i * c i) r : ℤ) := by linarith
    exact_mod_cast hZ
  rw [abel_sum_Ico r k (le_of_lt hr) d cZ]
  have hpart : ∀ j < k, 0 ≤ ∑ i ∈ Finset.Ico j k, d i := by
    intro j hj
    have hle : (halfSum k a j : ℤ) ≤ (halfSum k b j : ℤ) := by exact_mod_cast hdom j hj
    rw [hcast_half a j, hcast_half b j] at hle
    have hsumd : ∑ i ∈ Finset.Ico j k, d i =
        (∑ i ∈ Finset.Ico j k, bZ i) - (∑ i ∈ Finset.Ico j k, aZ i) := by
      rw [← Finset.sum_sub_distrib]
    linarith
  have hterm1 : 0 ≤ cZ r * ∑ i ∈ Finset.Ico r k, d i := by
    refine mul_nonneg ?_ (hpart r hr)
    simp only [cZ, dif_pos (show r < 2 * k by omega)]; exact Nat.cast_nonneg _
  have hterm2 : 0 ≤ ∑ j ∈ Finset.Ico (r + 1) k, (cZ j - cZ (j - 1)) * ∑ i ∈ Finset.Ico j k, d i := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    refine mul_nonneg ?_ (hpart j hj.2)
    have h1 : j < 2 * k := by omega
    have h2 : j - 1 < 2 * k := by omega
    simp only [cZ, dif_pos h1, dif_pos h2]
    have hcle := hc.2 ⟨j - 1, h2⟩ ⟨j, h1⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
    have hcleZ : (c ⟨j - 1, h2⟩ : ℤ) ≤ (c ⟨j, h1⟩ : ℤ) := by exact_mod_cast hcle
    linarith
  linarith

def walkCount {β : Type*} [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj] :
    ℕ → β → β → ℕ
  | 0, i, j => if i = j then 1 else 0
  | l + 1, i, j => ∑ z ∈ G.neighborFinset i, walkCount G l z j

lemma walkCount_succ_right {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) [DecidableRel G.Adj] (l : ℕ) (i j : β) :
    walkCount G (l + 1) i j = ∑ z ∈ G.neighborFinset j, walkCount G l i z := by
  induction l generalizing i j with
  | zero =>
    simp only [walkCount]
    by_cases hij : G.Adj i j
    · have hj : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i j).mpr hij
      have hi : i ∈ G.neighborFinset j := (SimpleGraph.mem_neighborFinset G j i).mpr hij.symm
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp
      · intro z _ hzi; simp [hzi.symm]
      · intro h; exact absurd hi h
      · intro z _ hzj; simp [hzj]
      · intro h; exact absurd hj h
    · have h1 : ∑ z ∈ G.neighborFinset i, (if z = j then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          rw [if_neg]; intro h; subst h
          exact hij ((SimpleGraph.mem_neighborFinset G i z).mp hz)
      have h2 : ∑ z ∈ G.neighborFinset j, (if i = z then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          rw [if_neg]; intro h; subst h
          exact hij ((SimpleGraph.mem_neighborFinset G j i).mp hz).symm
      rw [h1, h2]
  | succ l ih =>
    simp only [walkCount]
    calc ∑ z ∈ G.neighborFinset i, walkCount G (l + 1) z j
        = ∑ z ∈ G.neighborFinset i, ∑ w ∈ G.neighborFinset j, walkCount G l z w :=
            Finset.sum_congr rfl fun z _ => ih z j
      _ = ∑ w ∈ G.neighborFinset j, ∑ z ∈ G.neighborFinset i, walkCount G l z w :=
            Finset.sum_comm
      _ = ∑ w ∈ G.neighborFinset j, walkCount G (l + 1) i w := rfl

lemma walkCount_symm {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) [DecidableRel G.Adj] (l : ℕ) (i j : β) :
    walkCount G l i j = walkCount G l j i := by
  induction l generalizing i j with
  | zero =>
    simp only [walkCount]; by_cases h : i = j <;> simp [h, Ne.symm]
  | succ l ih =>
    rw [walkCount, walkCount_succ_right]
    exact Finset.sum_congr rfl fun z _ => ih z j

lemma adjOp_iterate_eq_sum_walkCount {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) [DecidableRel G.Adj] (l : ℕ) (a : β → ℕ) (j : β) :
    (adjOp G)^[l] a j = ∑ i : β, walkCount G l j i * a i := by
  induction l generalizing j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, walkCount]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    unfold adjOp
    calc ∑ z ∈ G.neighborFinset j, (adjOp G)^[l] a z
        = ∑ z ∈ G.neighborFinset j, ∑ i : β, walkCount G l z i * a i :=
            Finset.sum_congr rfl fun z _ => ih z
      _ = ∑ i : β, ∑ z ∈ G.neighborFinset j, walkCount G l z i * a i := Finset.sum_comm
      _ = ∑ i : β, walkCount G (l + 1) j i * a i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, walkCount]

lemma dom_pathAdj_iter_le_mul {k : ℕ} (l : ℕ) {a : Fin (2 * k) → ℕ} (ha : SymUnimodal k a) :
    Dom k ((pathAdj (2 * k))^[l] a)
      (fun i => a i * (pathAdj (2 * k))^[l] (fun _ => 1) i) := by
  have hsym_l : ∀ v, IsSym (2 * k) v → IsSym (2 * k) ((pathAdj (2 * k))^[l] v) := by
    intro v hv
    induction l with
    | zero => exact hv
    | succ m ih => rw [Function.iterate_succ_apply']; exact isSym_pathAdj ih
  have hsymL : IsSym (2 * k) ((pathAdj (2 * k))^[l] a) := hsym_l a ha.1
  have hsymR : IsSym (2 * k) (fun i => a i * (pathAdj (2 * k))^[l] (fun _ => 1) i) :=
    fun i => by dsimp only; rw [ha.1 i, hsym_l (fun _ => 1) (fun _ => rfl) i]
  intro r hr
  suffices hmid : midSum k ((pathAdj (2 * k))^[l] a) r ≤
      midSum k (fun i => a i * (pathAdj (2 * k))^[l] (fun _ => 1) i) r by
    rw [midSum_eq_two_mul_halfSum hsymL hr, midSum_eq_two_mul_halfSum hsymR hr] at hmid
    omega
  let I : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) => r ≤ i.val ∧ i.val < 2 * k - r)
  let O : Finset (Fin (2 * k)) := Iᶜ
  let M : Fin (2 * k) → Fin (2 * k) → ℕ := walkCount (pathG (2 * k)) l
  have hM_symm : ∀ i j, M i j = M j i := fun i j => walkCount_symm (pathG (2 * k)) l i j
  have hpart : ∀ f : Fin (2 * k) → ℕ, ∑ i : Fin (2 * k), f i = (∑ i ∈ I, f i) + (∑ i ∈ O, f i) := by
    intro f
    have h1 := Finset.sum_add_sum_compl I f
    exact h1.symm
  have hL : midSum k ((pathAdj (2 * k))^[l] a) r =
      (∑ j ∈ I, ∑ i ∈ I, M j i * a i) + (∑ j ∈ I, ∑ i ∈ O, M j i * a i) := by
    change ∑ j ∈ I, (adjOp (pathG (2 * k)))^[l] a j = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [adjOp_iterate_eq_sum_walkCount, hpart]
  have hR : midSum k (fun i => a i * (pathAdj (2 * k))^[l] (fun _ => 1) i) r =
      (∑ i ∈ I, ∑ j ∈ I, M i j * a i) + (∑ i ∈ I, ∑ j ∈ O, M i j * a i) := by
    change ∑ i ∈ I, a i * (adjOp (pathG (2 * k)))^[l] (fun _ => 1) i = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjOp_iterate_eq_sum_walkCount, Finset.mul_sum, hpart]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
  have hsame : ∑ j ∈ I, ∑ i ∈ I, M j i * a i = ∑ i ∈ I, ∑ j ∈ I, M i j * a i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM_symm j i]
  rw [hL, hR, hsame]
  refine Nat.add_le_add_left ?_ _
  let ar : ℕ := a ⟨r, by omega⟩
  have hle_O : ∀ i ∈ O, a i ≤ ar := by
    intro i hi
    simp only [O, I, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hlt : i.val < r
    · exact ha.2 i ⟨r, by omega⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
    · have hge : 2 * k - r ≤ i.val := by omega
      have hsym_i := ha.1 i
      rw [← hsym_i]
      exact ha.2 ⟨2 * k - 1 - i.val, by omega⟩ ⟨r, by omega⟩
        (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
  have hge_I : ∀ i ∈ I, ar ≤ a i := by
    intro i hi
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hik : i.val < k
    · exact ha.2 ⟨r, by omega⟩ i (by simp only [Fin.val_mk]; omega) hik
    · have hsym_i := ha.1 i
      rw [← hsym_i]
      exact ha.2 ⟨r, by omega⟩ ⟨2 * k - 1 - i.val, by omega⟩
        (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
  calc ∑ j ∈ I, ∑ i ∈ O, M j i * a i
      ≤ ∑ j ∈ I, ∑ i ∈ O, M j i * ar :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi =>
            Nat.mul_le_mul_left _ (hle_O i hi)
    _ = ∑ i ∈ I, ∑ j ∈ O, M i j * ar := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl
    _ ≤ ∑ i ∈ I, ∑ j ∈ O, M i j * a i :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
            Nat.mul_le_mul_left _ (hge_I i hi)

lemma rtree_dom_chain (k : ℕ) (hk : 1 ≤ k) :
    ∀ s : ℕ, ∀ t : RTree, t.size = s →
      Dom k ((RTree.chain (t.size - 1)).homVec (pathG (2 * k))) (t.homVec (pathG (2 * k))) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro t hsz
    cases t with
    | node cs =>
      cases cs with
      | nil =>
        have h1 : (RTree.node []).size = 1 := by simp [RTree.size]
        rw [h1]; exact Dom.refl k _
      | cons c cs' =>
        cases cs' with
        | nil =>
          have hc_sz : (RTree.node [c]).size = c.size + 1 := by simp [RTree.size]; omega
          have hc_lt : c.size < s := by rw [← hsz, hc_sz]; omega
          have hdom_c := ih c.size hc_lt c rfl
          have h1 : (RTree.chain ((RTree.node [c]).size - 1)).homVec (pathG (2 * k)) =
              pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) := by
            have hpos := RTree.size_pos c
            have hsub : (RTree.node [c]).size - 1 = (c.size - 1) + 1 := by rw [hc_sz]; omega
            rw [hsub, RTree.homVec_chain, RTree.homVec_chain, Function.iterate_succ_apply']
            rfl
          have h2 : (RTree.node [c]).homVec (pathG (2 * k)) =
              pathAdj (2 * k) (c.homVec (pathG (2 * k))) := by
            funext x; simp [RTree.homVec_node, pathAdj, adjOp]
          rw [h1, h2]
          exact dom_pathAdj hk (symUnimodal_rtree_homVec k _).1 (symUnimodal_rtree_homVec k _).1 hdom_c
        | cons c2 cs'' =>
          let u : RTree := RTree.node (c2 :: cs'')
          have hu_pos : 2 ≤ u.size := by
            have := RTree.size_pos c2; simp [u, RTree.size]; omega
          have hc_pos : 1 ≤ c.size := RTree.size_pos c
          have htot : (RTree.node (c :: c2 :: cs'')).size = c.size + u.size := by
            simp [u, RTree.size]; omega
          have hc_lt : c.size < s := by omega
          have hu_lt : u.size < s := by omega
          have hdom_c := ih c.size hc_lt c rfl
          have hdom_u := ih u.size hu_lt u rfl
          have hchain_split :
              (RTree.chain ((RTree.node (c :: c2 :: cs'')).size - 1)).homVec (pathG (2 * k)) =
                (pathAdj (2 * k))^[c.size] ((RTree.chain (u.size - 1)).homVec (pathG (2 * k))) := by
            rw [RTree.homVec_chain, RTree.homVec_chain]
            have hadd : (RTree.node (c :: c2 :: cs'')).size - 1 = c.size + (u.size - 1) := by omega
            rw [hadd]
            exact Function.iterate_add_apply (pathAdj (2 * k)) c.size (u.size - 1) (fun _ => 1)
          have hc_step : (pathAdj (2 * k))^[c.size] (fun _ => 1) =
              pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) := by
            rw [RTree.homVec_chain]
            have hadd : c.size = (c.size - 1) + 1 := by omega
            conv_lhs => rw [hadd]
            rw [Function.iterate_succ_apply']
            rfl
          have hnode_split : (RTree.node (c :: c2 :: cs'')).homVec (pathG (2 * k)) =
              fun i => u.homVec (pathG (2 * k)) i * pathAdj (2 * k) (c.homVec (pathG (2 * k))) i := by
            funext x
            simp only [RTree.homVec_node, u, List.map_cons, List.prod_cons, pathAdj, adjOp]
            ring
          rw [hchain_split, hnode_split]
          have hstep1 : Dom k
              ((pathAdj (2 * k))^[c.size] ((RTree.chain (u.size - 1)).homVec (pathG (2 * k))))
              (fun i => (RTree.chain (u.size - 1)).homVec (pathG (2 * k)) i *
                pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) i) := by
            rw [← hc_step]
            exact dom_pathAdj_iter_le_mul c.size (symUnimodal_rtree_homVec k _)
          have hstep2 : Dom k
              (fun i => (RTree.chain (u.size - 1)).homVec (pathG (2 * k)) i *
                pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) i)
              (fun i => u.homVec (pathG (2 * k)) i *
                pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) i) :=
            dom_mul_symUnimodal (symUnimodal_pathAdj (symUnimodal_rtree_homVec k _)) hdom_u
          have hstep3 : Dom k
              (fun i => u.homVec (pathG (2 * k)) i *
                pathAdj (2 * k) ((RTree.chain (c.size - 1)).homVec (pathG (2 * k))) i)
              (fun i => u.homVec (pathG (2 * k)) i *
                pathAdj (2 * k) (c.homVec (pathG (2 * k))) i) := by
            have h1 := dom_mul_symUnimodal (symUnimodal_rtree_homVec k u)
              (dom_pathAdj hk (symUnimodal_rtree_homVec k _).1 (symUnimodal_rtree_homVec k _).1 hdom_c)
            simpa only [mul_comm] using h1
          exact (hstep1.trans hstep2).trans hstep3

lemma hom_pathG_le_even {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) :
    hom (pathG m) (pathG (2 * k)) ≤ hom T (pathG (2 * k)) := by
  classical
  rcases exists_rtree_of_isTree m T hT (Fintype.card_fin m) ⟨0, hm⟩ with ⟨t, htsz, _, hthom⟩
  have hdom := rtree_dom_chain k hk t.size t rfl
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsz_eq : t.size = m := by simpa using htsz
  have hhalf := hdom 0 (by omega)
  have hmid : midSum k ((RTree.chain (t.size - 1)).homVec (pathG (2 * k))) 0 ≤
      midSum k (t.homVec (pathG (2 * k))) 0 := by
    rw [midSum_eq_two_mul_halfSum (symUnimodal_rtree_homVec k _).1 (by omega),
      midSum_eq_two_mul_halfSum (symUnimodal_rtree_homVec k _).1 (by omega)]
    omega
  have hmid0 : ∀ v : Fin (2 * k) → ℕ, midSum k v 0 = ∑ x : Fin (2 * k), v x := by
    intro v
    unfold midSum
    have hf : Finset.univ.filter (fun i : Fin (2 * k) => 0 ≤ i.val ∧ i.val < 2 * k - 0) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact ⟨Nat.zero_le _, i.isLt⟩
    rw [hf]
  rw [hmid0, hmid0] at hmid
  have hT_eq : hom T (pathG (2 * k)) = ∑ x : Fin (2 * k), t.homVec (pathG (2 * k)) x := by
    rw [hom_eq_sum_homRoot T ⟨0, hm⟩]
    exact Finset.sum_congr rfl fun x _ => (hthom (pathG (2 * k)) x).symm
  have hP_eq : hom (pathG m) (pathG (2 * k)) =
      ∑ x : Fin (2 * k), (RTree.chain (t.size - 1)).homVec (pathG (2 * k)) x := by
    rw [hsz_eq]
    conv_lhs => rw [hm_eq]
    rw [hom_pathG_eq_rtree_chain, RTree.hom]
  rw [hP_eq, hT_eq]
  exact hmid

lemma pathG_hom_val_diff_le {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {N : ℕ}
    (f : T →g pathG N) (u v : α) :
    ((f u).val : ℤ) - (f v).val ≤ (T.dist u v : ℤ) := by
  rw [← treePath_length_eq_dist hT u v]
  have aux : ∀ {a b : α} (w : T.Walk a b), ((f a).val : ℤ) - (f b).val ≤ (w.length : ℤ) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a1 a2 b h12 w' ih =>
      have hadj := f.map_rel h12
      simp only [pathG, SimpleGraph.pathGraph_adj] at hadj
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  exact aux (treePath hT u v)

lemma isTree_dist_lt_card {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (u v : Fin n) :
    T.dist u v < n := by
  rw [← treePath_length_eq_dist hT u v]
  have hnd := (treePath_isPath hT u v).support_nodup
  have hlen : (treePath hT u v).support.length = (treePath hT u v).length + 1 :=
    SimpleGraph.Walk.length_support _
  have hle : (treePath hT u v).support.length ≤ Fintype.card (Fin n) :=
    hnd.length_le_card
  simp only [Fintype.card_fin] at hle
  omega

lemma hom_pathG_succ_split {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ) :
    hom G (pathG (N + 1)) =
      hom G (pathG N) + Nat.card {f : G →g pathG (N + 1) // ∃ v : α, (f v).val = N} := by
  classical
  have hcard : Nat.card (G →g pathG (N + 1)) =
      Nat.card {f : G →g pathG (N + 1) // ∀ v : α, (f v).val < N} +
      Nat.card {f : G →g pathG (N + 1) // ∃ v : α, (f v).val = N} := by
    let P : (G →g pathG (N + 1)) → Prop := fun f => ∀ v : α, (f v).val < N
    have hneg : ∀ f : G →g pathG (N + 1), ¬ P f ↔ ∃ v : α, (f v).val = N := by
      intro f
      simp only [P, not_forall, not_lt]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨v, by have := (f v).isLt; omega⟩
      · rintro ⟨v, hv⟩; exact ⟨v, by omega⟩
    have heq : (G →g pathG (N + 1)) ≃
        {f : G →g pathG (N + 1) // P f} ⊕ {f : G →g pathG (N + 1) // ∃ v : α, (f v).val = N} :=
      (Equiv.sumCompl P).symm.trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight hneg))
    rw [Nat.card_congr heq, Nat.card_sum]
  have hlt_eq : {f : G →g pathG (N + 1) // ∀ v : α, (f v).val < N} ≃ (G →g pathG N) :=
    { toFun := fun f =>
        { toFun := fun v => ⟨(f.1 v).val, f.2 v⟩
          map_rel' := fun {a b} hab => by
            have := f.1.map_rel hab
            simp only [pathG, SimpleGraph.pathGraph_adj] at this ⊢
            exact this }
      invFun := fun g =>
        ⟨{ toFun := fun v => ⟨(g v).val, Nat.lt_succ_of_lt (g v).isLt⟩
           map_rel' := fun {a b} hab => by
             have := g.map_rel hab
             simp only [pathG, SimpleGraph.pathGraph_adj] at this ⊢
             exact this }, fun v => (g v).isLt⟩
      left_inv := fun f => by apply Subtype.ext; ext v; rfl
      right_inv := fun g => by ext v; rfl }
  unfold hom
  rw [hcard, Nat.card_congr hlt_eq]

lemma two_mul_hom_pathG_eq {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    2 * hom T (pathG n) = hom T (pathG (n - 1)) + hom T (pathG (n + 1)) := by
  have hn1 : (n - 1) + 1 = n := by omega
  have h1 : hom T (pathG n) = hom T (pathG (n - 1)) +
      Nat.card {f : T →g pathG n // ∃ v : Fin n, (f v).val = n - 1} := by
    have := hom_pathG_succ_split T (n - 1)
    rwa [hn1] at this
  have h2 := hom_pathG_succ_split T n
  have hbij : {f : T →g pathG (n + 1) // ∃ v : Fin n, (f v).val = n} ≃
      {f : T →g pathG n // ∃ v : Fin n, (f v).val = n - 1} :=
    { toFun := fun f =>
        have hpos : ∀ u : Fin n, 0 < (f.1 u).val := by
          intro u
          rcases f.2 with ⟨v, hv⟩
          have hdiff := pathG_hom_val_diff_le hT f.1 v u
          have hlt := isTree_dist_lt_card hT v u
          omega
        ⟨{ toFun := fun u => ⟨(f.1 u).val - 1, by have := (f.1 u).isLt; omega⟩
           map_rel' := fun {a b} hab => by
             have hadj := f.1.map_rel hab
             have ha := hpos a; have hb := hpos b
             simp only [pathG, SimpleGraph.pathGraph_adj] at hadj ⊢
             omega },
         by rcases f.2 with ⟨v, hv⟩; exact ⟨v, by simp [hv]⟩⟩
      invFun := fun g =>
        ⟨{ toFun := fun u => ⟨(g.1 u).val + 1, by have := (g.1 u).isLt; omega⟩
           map_rel' := fun {a b} hab => by
             have hadj := g.1.map_rel hab
             simp only [pathG, SimpleGraph.pathGraph_adj] at hadj ⊢
             omega },
         by rcases g.2 with ⟨v, hv⟩; exact ⟨v, by simp [hv]; omega⟩⟩
      left_inv := fun f => by
        apply Subtype.ext; ext u
        rcases f.2 with ⟨v, hv⟩
        have hdiff := pathG_hom_val_diff_le hT f.1 v u
        have hlt := isTree_dist_lt_card hT v u
        change (f.1 u).val - 1 + 1 = (f.1 u).val
        omega
      right_inv := fun g => by
        apply Subtype.ext; ext u
        change (g.1 u).val + 1 - 1 = (g.1 u).val
        omega }
  rw [Nat.card_congr hbij] at h2
  omega

lemma pathG_isTree {n : ℕ} (hn : 1 ≤ n) : (pathG n).IsTree := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro u v
    -- Walk directly from u to v along pathG n
    have hwalk : ∀ a b : Fin n, a.val ≤ b.val → (pathG n).Reachable a b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; exact SimpleGraph.Reachable.refl a
      | succ d ih =>
        have ha1 : a.val + 1 < n := by have := b.isLt; omega
        have hadj : (pathG n).Adj a ⟨a.val + 1, ha1⟩ := by
          simp [pathG, SimpleGraph.pathGraph_adj]
        exact hadj.reachable.trans
          (ih ⟨a.val + 1, ha1⟩ b (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega))
    rcases le_total u.val v.val with h | h
    · exact hwalk u v h
    · exact (hwalk v u h).symm
  · intro x c hc
    -- No cycle in pathG n: consider the maximum vertex index in c.support
    have hne : c.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
    rcases Finset.exists_max_image c.support.toFinset (fun v : Fin n => v.val) hne with ⟨m, hm_in, hm_max⟩
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_in
    -- Rotate cycle to start at m? Or use same trail argument: m has at most 1 neighbor ≤ m!
    have hm_uniq : ∀ z : Fin n, (pathG n).Adj m z → z ∈ c.support → z.val + 1 = m.val := by
      intro z hmz hz_supp
      have hz_le : z.val ≤ m.val := hm_max z (List.mem_toFinset.mpr hz_supp)
      simp only [pathG, SimpleGraph.pathGraph_adj] at hmz
      omega
    -- Same no-revisit argument on the trail c at vertex m whose only neighbor in c.support is m-1
    have htrail : ∀ {y z : Fin n} (w : (pathG n).Walk y z),
        w.IsTrail → (∀ v ∈ w.support, v.val ≤ m.val) → y ≠ m → z ≠ m → m ∉ w.support := by
      intro y z w hw hle hy hz
      induction w with
      | nil => simp [hy.symm]
      | @cons y1 y2 z hy12 w' ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        refine ⟨hy.symm, ?_⟩
        by_cases hy2 : y2 = m
        · subst y2
          cases w' with
          | nil => exact absurd rfl hz
          | @cons _ y3 _ hy23 w'' =>
            have h1 : y1.val ≤ m.val := hle y1 (by simp)
            have h3 : y3.val ≤ m.val := hle y3 (by simp)
            simp only [pathG, SimpleGraph.pathGraph_adj] at hy12 hy23
            have hy13 : y1 = y3 := Fin.ext (by omega)
            have hnd := hw.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
            have heq_e : s(y1, m) = s(m, y3) := by rw [hy13, Sym2.eq_swap]
            exact absurd (Or.inl heq_e) hnd.1
        · exact ih hw.of_cons (fun v hv => hle v (by simp [hv])) hy2 hz
    by_cases hxm : x = m
    · clear hm_uniq hm_supp
      revert c hc hm_in hm_max
      rw [hxm]
      intro c hc _ _ hm_max
      cases hce : c with
      | nil => exact hc.ne_nil hce
      | @cons _ z1 _ hz1 p1 =>
        cases p1 with
        | nil => exact absurd rfl hz1.ne
        | @cons _ z2 _ hz2 p2 =>
          have hlast : ∀ {a e : Fin n} (q : (pathG n).Walk a e), ¬ q.Nil →
              ∃ wp, (pathG n).Adj wp e ∧ wp ∈ q.support ∧ s(wp, e) ∈ q.edges := by
            intro a e q hq
            induction q with
            | nil => exact absurd SimpleGraph.Walk.Nil.nil hq
            | @cons a1 a2 e ha12 q' ihq =>
              cases q' with
              | nil => exact ⟨a1, ha12, by simp, by simp⟩
              | cons ha23 q'' =>
                rcases ihq (by simp) with ⟨wp, hwp, hwps, hmem⟩
                exact ⟨wp, hwp, List.mem_cons_of_mem _ hwps, List.mem_cons_of_mem _ hmem⟩
          rcases hlast (SimpleGraph.Walk.cons hz2 p2) (by simp) with ⟨wp, hwp, hwps, hmem_e⟩
          have hz1_le : z1.val ≤ m.val := hm_max z1 (List.mem_toFinset.mpr (by rw [hce]; simp))
          have hwp_le : wp.val ≤ m.val := hm_max wp (List.mem_toFinset.mpr (by
            rw [hce, SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hwps))
          simp only [pathG, SimpleGraph.pathGraph_adj] at hz1 hwp
          have heqz : z1 = wp := Fin.ext (by omega)
          have hnd := hc.isTrail.edges_nodup
          rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          have h1 : s(m, z1) = s(wp, m) := by rw [heqz, Sym2.eq_swap]
          exact hnd.1 (h1 ▸ hmem_e)
    · exact htrail c hc.isTrail (fun v hv => hm_max v (List.mem_toFinset.mpr hv)) hxm hxm hm_supp

lemma hom_pathG_le_hom_tree_pathG {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    hom (pathG n) (pathG n) ≤ hom T (pathG n) := by
  by_cases heven : Even n
  · rcases heven with ⟨k, hk⟩
    have hn_eq : n = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    subst hn_eq
    exact hom_pathG_le_even (by omega) hk1 hT
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    rcases hodd with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    have hP := two_mul_hom_pathG_eq hn (pathG_isTree (by omega : 1 ≤ n))
    have hTavg := two_mul_hom_pathG_eq hn hT
    have hlo : hom (pathG n) (pathG (n - 1)) ≤ hom T (pathG (n - 1)) := by
      have heq : n - 1 = 2 * k := by omega
      rw [heq]
      exact hom_pathG_le_even (by omega) hk1 hT
    have hhi : hom (pathG n) (pathG (n + 1)) ≤ hom T (pathG (n + 1)) := by
      have heq : n + 1 = 2 * (k + 1) := by omega
      rw [heq]
      exact hom_pathG_le_even (by omega) (by omega) hT
    omega

/-! ### Module D: 3-leaf starlike trees (`hom T (pathG n) ≤ hom T T`) -/

lemma funny_mul (a1 a2 b1 b2 c1 c2 d1 d2 : ℕ)
    (hca1 : c1 ≤ a1) (hda1 : d1 ≤ a1) (hca2 : c2 ≤ a2) (hda2 : d2 ≤ a2)
    (h1 : c1 + d1 ≤ a1 + b1) (h2 : c2 + d2 ≤ a2 + b2) :
    c1 * c2 ≤ a1 * a2 ∧ d1 * d2 ≤ a1 * a2 ∧ c1 * c2 + d1 * d2 ≤ a1 * a2 + b1 * b2 := by
  refine ⟨Nat.mul_le_mul hca1 hca2, Nat.mul_le_mul hda1 hda2, ?_⟩
  by_cases hs1 : c1 + d1 ≤ a1
  · calc c1 * c2 + d1 * d2 ≤ c1 * a2 + d1 * a2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hca2) (Nat.mul_le_mul_left _ hda2)
      _ = (c1 + d1) * a2 := by ring
      _ ≤ a1 * a2 := Nat.mul_le_mul_right _ hs1
      _ ≤ a1 * a2 + b1 * b2 := Nat.le_add_right _ _
  · by_cases hs2 : c2 + d2 ≤ a2
    · calc c1 * c2 + d1 * d2 ≤ a1 * c2 + a1 * d2 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hca1) (Nat.mul_le_mul_right _ hda1)
        _ = a1 * (c2 + d2) := by ring
        _ ≤ a1 * a2 := Nat.mul_le_mul_left _ hs2
        _ ≤ a1 * a2 + b1 * b2 := Nat.le_add_right _ _
    · have hb1 : c1 + d1 - a1 ≤ b1 := by omega
      have hb2 : c2 + d2 - a2 ≤ b2 := by omega
      have hmul : (c1 + d1 - a1) * (c2 + d2 - a2) ≤ b1 * b2 := Nat.mul_le_mul hb1 hb2
      have hZ : (c1 : ℤ) * c2 + d1 * d2 ≤ a1 * a2 + ((c1 : ℤ) + d1 - a1) * (c2 + d2 - a2) := by
        have hid : (a1 : ℤ) * a2 + ((c1 : ℤ) + d1 - a1) * (c2 + d2 - a2) - (c1 * c2 + d1 * d2) =
            ((a1 : ℤ) - c1) * (a2 - d2) + ((a1 : ℤ) - d1) * (a2 - c2) := by ring
        have hnn1 : 0 ≤ ((a1 : ℤ) - c1) * (a2 - d2) := mul_nonneg (by omega) (by omega)
        have hnn2 : 0 ≤ ((a1 : ℤ) - d1) * (a2 - c2) := mul_nonneg (by omega) (by omega)
        linarith
      have hcast : ((c1 + d1 - a1 : ℕ) : ℤ) = (c1 : ℤ) + d1 - a1 := by omega
      have hcast2 : ((c2 + d2 - a2 : ℕ) : ℤ) = (c2 : ℤ) + d2 - a2 := by omega
      have hmulZ : ((c1 + d1 - a1 : ℕ) : ℤ) * ((c2 + d2 - a2 : ℕ) : ℤ) ≤ (b1 : ℤ) * b2 := by
        exact_mod_cast hmul
      rw [hcast, hcast2] at hmulZ
      have hfinZ : (c1 : ℤ) * c2 + d1 * d2 ≤ a1 * a2 + b1 * b2 := by linarith
      exact_mod_cast hfinZ

lemma adjOp_mono {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    {u v : β → ℕ} (h : ∀ x, u x ≤ v x) (x : β) : adjOp G u x ≤ adjOp G v x :=
  Finset.sum_le_sum fun y _ => h y

lemma adjOp_iter_mono_step {β : Type*} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (hdeg : ∀ x : β, 1 ≤ G.degree x) (r : ℕ) (x : β) :
    (adjOp G)^[r] (fun _ => 1) x ≤ (adjOp G)^[r + 1] (fun _ => 1) x := by
  induction r generalizing x with
  | zero =>
    change 1 ≤ ∑ _y ∈ G.neighborFinset x, 1
    rw [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg x
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact adjOp_mono G ih x

abbrev TriVert (a b k : ℕ) := Fin a ⊕ Fin (k + 1) ⊕ Fin b

def triPathAdj (a b k : ℕ) : TriVert a b k → TriVert a b k → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr (.inl p) => i.val = 0 ∧ p.val = 0
  | .inr (.inl p), .inl i => i.val = 0 ∧ p.val = 0
  | .inr (.inl p), .inr (.inl q) => p.val + 1 = q.val ∨ q.val + 1 = p.val
  | .inr (.inl p), .inr (.inr j) => p.val = k ∧ j.val = 0
  | .inr (.inr j), .inr (.inl p) => p.val = k ∧ j.val = 0
  | .inr (.inr i), .inr (.inr j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def triStarAdj (a b k : ℕ) : TriVert a b k → TriVert a b k → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr (.inl p) => i.val = 0 ∧ p.val = 0
  | .inr (.inl p), .inl i => i.val = 0 ∧ p.val = 0
  | .inr (.inl p), .inr (.inl q) => p.val + 1 = q.val ∨ q.val + 1 = p.val
  | .inr (.inl p), .inr (.inr j) => p.val = 0 ∧ j.val = 0
  | .inr (.inr j), .inr (.inl p) => p.val = 0 ∧ j.val = 0
  | .inr (.inr i), .inr (.inr j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def triPath (a b k : ℕ) : SimpleGraph (TriVert a b k) where
  Adj := triPathAdj a b k
  symm := ⟨fun x y h => by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact h.symm
      | inr y => cases y with | inl p => exact h | inr j => exact h
    | inr x =>
      cases x with
      | inl p =>
        cases y with
        | inl i => exact h
        | inr y => cases y with | inl q => exact h.symm | inr j => exact h
      | inr i =>
        cases y with
        | inl j => exact h
        | inr y => cases y with | inl p => exact h | inr j => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl i => simp [triPathAdj] at h
    | inr x => cases x with | inl p => simp [triPathAdj] at h | inr j => simp [triPathAdj] at h⟩

def triStar (a b k : ℕ) : SimpleGraph (TriVert a b k) where
  Adj := triStarAdj a b k
  symm := ⟨fun x y h => by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact h.symm
      | inr y => cases y with | inl p => exact h | inr j => exact h
    | inr x =>
      cases x with
      | inl p =>
        cases y with
        | inl i => exact h
        | inr y => cases y with | inl q => exact h.symm | inr j => exact h
      | inr i =>
        cases y with
        | inl j => exact h
        | inr y => cases y with | inl p => exact h | inr j => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl i => simp [triStarAdj] at h
    | inr x => cases x with | inl p => simp [triStarAdj] at h | inr j => simp [triStarAdj] at h⟩

instance triPath_decidableRel (a b k : ℕ) : DecidableRel (triPath a b k).Adj := by
  intro x y
  cases x with
  | inl i => cases y with | inl j => exact inferInstanceAs (Decidable (_ ∨ _)) | inr y => cases y with | inl p => exact inferInstanceAs (Decidable (_ ∧ _)) | inr j => exact inferInstanceAs (Decidable False)
  | inr x => cases x with
    | inl p => cases y with | inl i => exact inferInstanceAs (Decidable (_ ∧ _)) | inr y => cases y with | inl q => exact inferInstanceAs (Decidable (_ ∨ _)) | inr j => exact inferInstanceAs (Decidable (_ ∧ _))
    | inr i => cases y with | inl j => exact inferInstanceAs (Decidable False) | inr y => cases y with | inl p => exact inferInstanceAs (Decidable (_ ∧ _)) | inr j => exact inferInstanceAs (Decidable (_ ∨ _))

instance triStar_decidableRel (a b k : ℕ) : DecidableRel (triStar a b k).Adj := by
  intro x y
  cases x with
  | inl i => cases y with | inl j => exact inferInstanceAs (Decidable (_ ∨ _)) | inr y => cases y with | inl p => exact inferInstanceAs (Decidable (_ ∧ _)) | inr j => exact inferInstanceAs (Decidable False)
  | inr x => cases x with
    | inl p => cases y with | inl i => exact inferInstanceAs (Decidable (_ ∧ _)) | inr y => cases y with | inl q => exact inferInstanceAs (Decidable (_ ∨ _)) | inr j => exact inferInstanceAs (Decidable (_ ∧ _))
    | inr i => cases y with | inl j => exact inferInstanceAs (Decidable False) | inr y => cases y with | inl p => exact inferInstanceAs (Decidable (_ ∧ _)) | inr j => exact inferInstanceAs (Decidable (_ ∨ _))

def triPath_swap (a b k : ℕ) : triPath a b k ≃g triPath b a k where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl p) => .inr (.inl ⟨k - p.val, by omega⟩)
    | .inr (.inr j) => .inl j
  invFun
    | .inl j => .inr (.inr j)
    | .inr (.inl p) => .inr (.inl ⟨k - p.val, by omega⟩)
    | .inr (.inr i) => .inl i
  left_inv x := by
    cases x with
    | inl i => rfl
    | inr x => cases x with | inl p => simp only [Sum.inr.injEq, Sum.inl.injEq]; apply Fin.ext; simp only [Fin.val_mk]; omega | inr j => rfl
  right_inv x := by
    cases x with
    | inl j => rfl
    | inr x => cases x with | inl p => simp only [Sum.inr.injEq, Sum.inl.injEq]; apply Fin.ext; simp only [Fin.val_mk]; omega | inr i => rfl
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [triPath, triPathAdj]
      | inr y => cases y with
        | inl p =>
          have := p.isLt
          change (k - p.val = k ∧ i.val = 0) ↔ (i.val = 0 ∧ p.val = 0)
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
        | inr j => simp [triPath, triPathAdj]
    | inr x => cases x with
      | inl p =>
        have := p.isLt
        cases y with
        | inl i =>
          change (k - p.val = k ∧ i.val = 0) ↔ (i.val = 0 ∧ p.val = 0)
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
        | inr y => cases y with
          | inl q => have := q.isLt; simp [triPath, triPathAdj]; omega
          | inr j =>
            change (j.val = 0 ∧ k - p.val = 0) ↔ (p.val = k ∧ j.val = 0)
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
      | inr i =>
        cases y with
        | inl j => simp [triPath, triPathAdj]
        | inr y => cases y with
          | inl p =>
            have := p.isLt
            change (i.val = 0 ∧ k - p.val = 0) ↔ (p.val = k ∧ i.val = 0)
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
          | inr j => simp [triPath, triPathAdj]

def triStar_swap (a b k : ℕ) : triStar a b k ≃g triStar b a k where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl p) => .inr (.inl p)
    | .inr (.inr j) => .inl j
  invFun
    | .inl j => .inr (.inr j)
    | .inr (.inl p) => .inr (.inl p)
    | .inr (.inr i) => .inl i
  left_inv x := by cases x with | inl _ => rfl | inr x => cases x <;> rfl
  right_inv x := by cases x with | inl _ => rfl | inr x => cases x <;> rfl
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i => cases y with | inl j => simp [triStar, triStarAdj] | inr y => cases y with | inl p => simp [triStar, triStarAdj]; tauto | inr j => simp [triStar, triStarAdj]
    | inr x => cases x with
      | inl p => cases y with | inl i => simp [triStar, triStarAdj]; tauto | inr y => cases y with | inl q => simp [triStar, triStarAdj] | inr j => simp [triStar, triStarAdj]; tauto
      | inr i => cases y with | inl j => simp [triStar, triStarAdj] | inr y => cases y with | inl p => simp [triStar, triStarAdj]; tauto | inr j => simp [triStar, triStarAdj]

lemma adjOp_iter_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (r : ℕ) (x : α) :
    (adjOp H)^[r] (fun _ => 1) (e x) = (adjOp G)^[r] (fun _ => 1) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ∑ y ∈ H.neighborFinset (e x), (adjOp H)^[r] (fun _ => 1) y =
      ∑ z ∈ G.neighborFinset x, (adjOp G)^[r] (fun _ => 1) z
    refine Finset.sum_bij (fun y _ => e.symm y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      have := e.symm.map_rel_iff.mpr hy
      simpa using this
    · intro y1 _ y2 _ h; exact e.symm.injective h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      exact ⟨e z, (SimpleGraph.mem_neighborFinset H (e x) (e z)).mpr (e.map_rel_iff.mpr hz), e.symm_apply_apply z⟩
    · intro y _
      have := ih (e.symm y)
      simpa using this

def triPath_iso_pathG (a b k : ℕ) : triPath a b k ≃g pathG (a + b + k + 1) where
  toFun
    | .inl i => ⟨a - 1 - i.val, by omega⟩
    | .inr (.inl p) => ⟨a + p.val, by omega⟩
    | .inr (.inr j) => ⟨a + k + 1 + j.val, by omega⟩
  invFun z :=
    if h1 : z.val < a then .inl ⟨a - 1 - z.val, by omega⟩
    else if h2 : z.val < a + k + 1 then .inr (.inl ⟨z.val - a, by omega⟩)
    else .inr (.inr ⟨z.val - (a + k + 1), by omega⟩)
  left_inv x := by
    cases x with
    | inl i =>
      have hi := i.isLt
      simp only [Fin.val_mk, show a - 1 - i.val < a by omega, ↓reduceDIte, Sum.inl.injEq]
      apply Fin.ext; simp only [Fin.val_mk]; omega
    | inr x =>
      cases x with
      | inl p =>
        have hp := p.isLt
        simp only [Fin.val_mk, show ¬ a + p.val < a by omega, show a + p.val < a + k + 1 by omega,
          ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq]
        apply Fin.ext; simp only [Fin.val_mk]; omega
      | inr j =>
        have hj := j.isLt
        simp only [Fin.val_mk, show ¬ a + k + 1 + j.val < a by omega,
          show ¬ a + k + 1 + j.val < a + k + 1 by omega, ↓reduceDIte, Sum.inr.injEq]
        apply Fin.ext; simp only [Fin.val_mk]; omega
  right_inv z := by
    have hz := z.isLt
    by_cases h1 : z.val < a
    · simp only [h1, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_mk]; omega
    · by_cases h2 : z.val < a + k + 1
      · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_mk]; omega
      · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_mk]; omega
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i =>
      have hi := i.isLt
      cases y with
      | inl j => have hj := j.isLt; simp [pathG, SimpleGraph.pathGraph_adj, triPath, triPathAdj]; omega
      | inr y => cases y with
        | inl p =>
          have hp := p.isLt
          simp only [pathG, SimpleGraph.pathGraph_adj]
          change ((a - 1 - i.val) + 1 = a + p.val ∨ (a + p.val) + 1 = a - 1 - i.val) ↔ (i.val = 0 ∧ p.val = 0)
          constructor
          · rintro (h | h) <;> exact ⟨by omega, by omega⟩
          · rintro ⟨h1, h2⟩; left; omega
        | inr j => have hj := j.isLt; simp [pathG, SimpleGraph.pathGraph_adj, triPath, triPathAdj]; omega
    | inr x => cases x with
      | inl p =>
        have hp := p.isLt
        cases y with
        | inl i =>
          have hi := i.isLt
          simp only [pathG, SimpleGraph.pathGraph_adj]
          change ((a + p.val) + 1 = a - 1 - i.val ∨ (a - 1 - i.val) + 1 = a + p.val) ↔ (i.val = 0 ∧ p.val = 0)
          constructor
          · rintro (h | h) <;> exact ⟨by omega, by omega⟩
          · rintro ⟨h1, h2⟩; right; omega
        | inr y => cases y with
          | inl q => have hq := q.isLt; simp [pathG, SimpleGraph.pathGraph_adj, triPath, triPathAdj]; omega
          | inr j =>
            have hj := j.isLt
            simp only [pathG, SimpleGraph.pathGraph_adj]
            change ((a + p.val) + 1 = a + k + 1 + j.val ∨ (a + k + 1 + j.val) + 1 = a + p.val) ↔ (p.val = k ∧ j.val = 0)
            constructor
            · rintro (h | h) <;> exact ⟨by omega, by omega⟩
            · rintro ⟨h1, h2⟩; left; omega
      | inr i =>
        have hi := i.isLt
        cases y with
        | inl j => have hj := j.isLt; simp [pathG, SimpleGraph.pathGraph_adj, triPath, triPathAdj]; omega
        | inr y => cases y with
          | inl p =>
            have hp := p.isLt
            simp only [pathG, SimpleGraph.pathGraph_adj]
            change ((a + k + 1 + i.val) + 1 = a + p.val ∨ (a + p.val) + 1 = a + k + 1 + i.val) ↔ (p.val = k ∧ i.val = 0)
            constructor
            · rintro (h | h) <;> exact ⟨by omega, by omega⟩
            · rintro ⟨h1, h2⟩; right; omega
          | inr j => have hj := j.isLt; simp [pathG, SimpleGraph.pathGraph_adj, triPath, triPathAdj]; omega

-- Explicit adjOp evaluations on triPath and triStar
lemma adjOp_triPath_inl {a b k : ℕ} (v : TriVert a b k → ℕ) (i : Fin a) :
    adjOp (triPath a b k) v (.inl i) =
      (if h0 : i.val = 0 then v (.inr (.inl ⟨0, Nat.succ_pos k⟩))
       else v (.inl ⟨i.val - 1, by omega⟩)) +
      (if h1 : i.val + 1 < a then v (.inl ⟨i.val + 1, h1⟩) else 0) := by
  unfold adjOp
  have hmem : ∀ z : TriVert a b k, z ∈ (triPath a b k).neighborFinset (.inl i) ↔
      (∃ j : Fin a, z = .inl j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
      (z = .inr (.inl ⟨0, Nat.succ_pos k⟩) ∧ i.val = 0) := by
    intro z
    rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl j => simp [triPath, triPathAdj]
    | inr z => cases z with
      | inl p => simp only [triPath, triPathAdj, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.val_mk,
          reduceCtorEq, false_and, exists_false, false_or]; tauto
      | inr j => simp [triPath, triPathAdj]
  by_cases h0 : i.val = 0
  · by_cases h1 : i.val + 1 < a
    · have hset : (triPath a b k).neighborFinset (.inl i) =
          {.inr (.inl ⟨0, Nat.succ_pos k⟩), .inl ⟨i.val + 1, h1⟩} := by
        ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨j, rfl, hj⟩ | ⟨rfl, _⟩)
          · right; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
          · left; rfl
        · rintro (rfl | rfl)
          · right; exact ⟨rfl, h0⟩
          · left; exact ⟨⟨i.val + 1, h1⟩, rfl, Or.inl rfl⟩
      rw [hset, Finset.sum_pair (by simp), dif_pos h0, dif_pos h1]
    · have hset : (triPath a b k).neighborFinset (.inl i) = {.inr (.inl ⟨0, Nat.succ_pos k⟩)} := by
        ext z; rw [hmem]; simp only [Finset.mem_singleton]
        constructor
        · rintro (⟨j, rfl, hj⟩ | ⟨rfl, _⟩)
          · exfalso; have := j.isLt; omega
          · rfl
        · rintro rfl; right; exact ⟨rfl, h0⟩
      rw [hset, Finset.sum_singleton, dif_pos h0, dif_neg h1, add_zero]
  · by_cases h1 : i.val + 1 < a
    · have hset : (triPath a b k).neighborFinset (.inl i) =
          {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, h1⟩} := by
        ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨j, rfl, hj⟩ | ⟨_, hi0⟩)
          · rcases hj with hj | hj
            · right; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
            · left; congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
          · exact absurd hi0 h0
        · rintro (rfl | rfl)
          · left; exact ⟨⟨i.val - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
          · left; exact ⟨⟨i.val + 1, h1⟩, rfl, Or.inl rfl⟩
      rw [hset, Finset.sum_pair, dif_neg h0, dif_pos h1]
      intro h; have := congrArg Fin.val (Sum.inl.inj h); simp only [Fin.val_mk] at this; omega
    · have hset : (triPath a b k).neighborFinset (.inl i) = {.inl ⟨i.val - 1, by omega⟩} := by
        ext z; rw [hmem]; simp only [Finset.mem_singleton]
        constructor
        · rintro (⟨j, rfl, hj⟩ | ⟨_, hi0⟩)
          · congr 1; apply Fin.ext; simp only [Fin.val_mk]; have := j.isLt; omega
          · exact absurd hi0 h0
        · rintro rfl
          left; exact ⟨⟨i.val - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
      rw [hset, Finset.sum_singleton, dif_neg h0, dif_neg h1, add_zero]

lemma adjOp_triStar_inl {a b k : ℕ} (v : TriVert a b k → ℕ) (i : Fin a) :
    adjOp (triStar a b k) v (.inl i) =
      (if h0 : i.val = 0 then v (.inr (.inl ⟨0, Nat.succ_pos k⟩))
       else v (.inl ⟨i.val - 1, by omega⟩)) +
      (if h1 : i.val + 1 < a then v (.inl ⟨i.val + 1, h1⟩) else 0) := by
  have hsame : (triStar a b k).neighborFinset (.inl i) = (triPath a b k).neighborFinset (.inl i) := by
    ext z; simp only [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl j => rfl
    | inr z => cases z <;> rfl
  unfold adjOp; rw [hsame]; exact adjOp_triPath_inl v i

lemma adjOp_triPath_inr_inr {a b k : ℕ} (v : TriVert a b k → ℕ) (j : Fin b) :
    adjOp (triPath a b k) v (.inr (.inr j)) =
      (if h0 : j.val = 0 then v (.inr (.inl ⟨k, Nat.lt_succ_self k⟩))
       else v (.inr (.inr ⟨j.val - 1, by omega⟩))) +
      (if h1 : j.val + 1 < b then v (.inr (.inr ⟨j.val + 1, h1⟩)) else 0) := by
  let v' : TriVert b a k → ℕ := fun z => v ((triPath_swap a b k).symm z)
  have h1 : adjOp (triPath a b k) v (.inr (.inr j)) = adjOp (triPath b a k) v' (.inl j) := by
    unfold adjOp
    refine Finset.sum_bij (fun z _ => (triPath_swap a b k) z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact (triPath_swap a b k).map_rel_iff.mpr hz
    · intro z1 _ z2 _ h; exact (triPath_swap a b k).injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨(triPath_swap a b k).symm w,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have := (triPath_swap a b k).symm.map_rel_iff.mpr hw; simpa [triPath_swap] using this),
        (triPath_swap a b k).apply_symm_apply w⟩
    · intro z _; simp [v']
  rw [h1, adjOp_triPath_inl]
  simp only [v', triPath_swap, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk, Nat.sub_zero]

lemma adjOp_triStar_inr_inr {a b k : ℕ} (v : TriVert a b k → ℕ) (j : Fin b) :
    adjOp (triStar a b k) v (.inr (.inr j)) =
      (if h0 : j.val = 0 then v (.inr (.inl ⟨0, Nat.succ_pos k⟩))
       else v (.inr (.inr ⟨j.val - 1, by omega⟩))) +
      (if h1 : j.val + 1 < b then v (.inr (.inr ⟨j.val + 1, h1⟩)) else 0) := by
  let v' : TriVert b a k → ℕ := fun z => v ((triStar_swap a b k).symm z)
  have h1 : adjOp (triStar a b k) v (.inr (.inr j)) = adjOp (triStar b a k) v' (.inl j) := by
    unfold adjOp
    refine Finset.sum_bij (fun z _ => (triStar_swap a b k) z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact (triStar_swap a b k).map_rel_iff.mpr hz
    · intro z1 _ z2 _ h; exact (triStar_swap a b k).injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨(triStar_swap a b k).symm w,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have := (triStar_swap a b k).symm.map_rel_iff.mpr hw; simpa [triStar_swap] using this),
        (triStar_swap a b k).apply_symm_apply w⟩
    · intro z _; simp [v']
  rw [h1, adjOp_triStar_inl]
  simp only [v', triStar_swap, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]

lemma adjOp_triPath_mid {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (v : TriVert a b k → ℕ) (p : Fin (k + 1)) :
    adjOp (triPath a b k) v (.inr (.inl p)) =
      (if h0 : p.val = 0 then v (.inl ⟨0, ha⟩)
       else v (.inr (.inl ⟨p.val - 1, by omega⟩))) +
      (if hk' : p.val = k then v (.inr (.inr ⟨0, hb⟩))
       else v (.inr (.inl ⟨p.val + 1, by omega⟩))) := by
  unfold adjOp
  have hp := p.isLt
  have hmem : ∀ z : TriVert a b k, z ∈ (triPath a b k).neighborFinset (.inr (.inl p)) ↔
      (z = .inl ⟨0, ha⟩ ∧ p.val = 0) ∨
      (∃ q : Fin (k + 1), z = .inr (.inl q) ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨
      (z = .inr (.inr ⟨0, hb⟩) ∧ p.val = k) := by
    intro z
    rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp only [triPath, triPathAdj, Sum.inl.injEq, Fin.ext_iff,
        reduceCtorEq, false_and, exists_false, or_false]
    | inr z => cases z with
      | inl q => simp [triPath, triPathAdj]
      | inr j => simp only [triPath, triPathAdj, Sum.inr.injEq, Fin.ext_iff,
          reduceCtorEq, false_and, exists_false, false_or]; tauto
  by_cases h0 : p.val = 0
  · have hnk : p.val ≠ k := by omega
    have hset : (triPath a b k).neighborFinset (.inr (.inl p)) =
        {.inl ⟨0, ha⟩, .inr (.inl ⟨p.val + 1, by omega⟩)} := by
      ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨q, rfl, hq⟩ | ⟨_, hpk⟩)
        · left; rfl
        · right; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
        · exact absurd hpk hnk
      · rintro (rfl | rfl)
        · left; exact ⟨rfl, h0⟩
        · right; left; exact ⟨⟨p.val + 1, by omega⟩, rfl, Or.inl rfl⟩
    rw [hset, Finset.sum_pair (by simp), dif_pos h0, dif_neg hnk]
  · by_cases hk' : p.val = k
    · have hset : (triPath a b k).neighborFinset (.inr (.inl p)) =
          {.inr (.inl ⟨p.val - 1, by omega⟩), .inr (.inr ⟨0, hb⟩)} := by
        ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hp0⟩ | ⟨q, rfl, hq⟩ | ⟨rfl, _⟩)
          · exact absurd hp0 h0
          · left; congr 2; apply Fin.ext; simp only [Fin.val_mk]; have := q.isLt; omega
          · right; rfl
        · rintro (rfl | rfl)
          · right; left; exact ⟨⟨p.val - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
          · right; right; exact ⟨rfl, hk'⟩
      rw [hset, Finset.sum_pair (by simp), dif_neg h0, dif_pos hk']
    · have hset : (triPath a b k).neighborFinset (.inr (.inl p)) =
          {.inr (.inl ⟨p.val - 1, by omega⟩), .inr (.inl ⟨p.val + 1, by omega⟩)} := by
        ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hp0⟩ | ⟨q, rfl, hq⟩ | ⟨_, hpk⟩)
          · exact absurd hp0 h0
          · rcases hq with hq | hq
            · right; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
            · left; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
          · exact absurd hpk hk'
        · rintro (rfl | rfl)
          · right; left; exact ⟨⟨p.val - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
          · right; left; exact ⟨⟨p.val + 1, by omega⟩, rfl, Or.inl rfl⟩
      rw [hset, Finset.sum_pair, dif_neg h0, dif_neg hk']
      intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); simp at this

lemma adjOp_triStar_mid {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (v : TriVert a b k → ℕ) (p : Fin (k + 1)) :
    adjOp (triStar a b k) v (.inr (.inl p)) =
      if h0 : p.val = 0 then
        v (.inl ⟨0, ha⟩) + v (.inr (.inr ⟨0, hb⟩)) + v (.inr (.inl ⟨1, by omega⟩))
      else if hk' : p.val = k then
        v (.inr (.inl ⟨k - 1, by omega⟩))
      else
        v (.inr (.inl ⟨p.val - 1, by omega⟩)) + v (.inr (.inl ⟨p.val + 1, by omega⟩)) := by
  unfold adjOp
  have hp := p.isLt
  have hmem : ∀ z : TriVert a b k, z ∈ (triStar a b k).neighborFinset (.inr (.inl p)) ↔
      (z = .inl ⟨0, ha⟩ ∧ p.val = 0) ∨
      (∃ q : Fin (k + 1), z = .inr (.inl q) ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨
      (z = .inr (.inr ⟨0, hb⟩) ∧ p.val = 0) := by
    intro z
    rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp only [triStar, triStarAdj, Sum.inl.injEq, Fin.ext_iff,
        reduceCtorEq, false_and, exists_false, or_false]
    | inr z => cases z with
      | inl q => simp [triStar, triStarAdj]
      | inr j => simp only [triStar, triStarAdj, Sum.inr.injEq, Fin.ext_iff,
          reduceCtorEq, false_and, exists_false, false_or]; tauto
  by_cases h0 : p.val = 0
  · rw [dif_pos h0]
    have hset : (triStar a b k).neighborFinset (.inr (.inl p)) =
        {.inl ⟨0, ha⟩, .inr (.inr ⟨0, hb⟩), .inr (.inl ⟨1, by omega⟩)} := by
      ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨q, rfl, hq⟩ | ⟨rfl, _⟩)
        · left; rfl
        · right; right; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
        · right; left; rfl
      · rintro (rfl | rfl | rfl)
        · left; exact ⟨rfl, h0⟩
        · right; right; exact ⟨rfl, h0⟩
        · right; left; exact ⟨⟨1, by omega⟩, rfl, Or.inl (by simp only [Fin.val_mk]; omega)⟩
    rw [hset, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  · rw [dif_neg h0]
    by_cases hk' : p.val = k
    · rw [dif_pos hk']
      have hset : (triStar a b k).neighborFinset (.inr (.inl p)) =
          {.inr (.inl ⟨k - 1, by omega⟩)} := by
        ext z; rw [hmem]; simp only [Finset.mem_singleton]
        constructor
        · rintro (⟨_, hp0⟩ | ⟨q, rfl, hq⟩ | ⟨_, hp0⟩)
          · exact absurd hp0 h0
          · congr 2; apply Fin.ext; simp only [Fin.val_mk]; have := q.isLt; omega
          · exact absurd hp0 h0
        · rintro rfl
          right; left; exact ⟨⟨k - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
      rw [hset, Finset.sum_singleton]
    · rw [dif_neg hk']
      have hset : (triStar a b k).neighborFinset (.inr (.inl p)) =
          {.inr (.inl ⟨p.val - 1, by omega⟩), .inr (.inl ⟨p.val + 1, by omega⟩)} := by
        ext z; rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hp0⟩ | ⟨q, rfl, hq⟩ | ⟨_, hp0⟩)
          · exact absurd hp0 h0
          · rcases hq with hq | hq
            · right; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
            · left; congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega
          · exact absurd hp0 h0
        · rintro (rfl | rfl)
          · right; left; exact ⟨⟨p.val - 1, by omega⟩, rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩
          · right; left; exact ⟨⟨p.val + 1, by omega⟩, rfl, Or.inl rfl⟩
      rw [hset, Finset.sum_pair]
      intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); simp at this

lemma triPath_degree_pos {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (v : TriVert a b k) : 1 ≤ (triPath a b k).degree v := by
  have h1 : (triPath a b k).degree v = adjOp (triPath a b k) (fun _ => 1) v := by
    simp [adjOp, SimpleGraph.card_neighborFinset_eq_degree]
  rw [h1]
  cases v with
  | inl i => rw [adjOp_triPath_inl]; split_ifs <;> omega
  | inr v => cases v with
    | inl p => rw [adjOp_triPath_mid ha hb hk]; split_ifs <;> omega
    | inr j => rw [adjOp_triPath_inr_inr]; split_ifs <;> omega

-- Unified KC inequality for ALL k ≥ 1 (covers both even and odd k!)
lemma tri_kc_path_ineq {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    ∀ r : ℕ,
      (∀ i : Fin a,
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inl i) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inl i)) ∧
      (∀ j : Fin b,
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inr j)) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inr j))) ∧
      (∀ p q : Fin (k + 1), p.val + q.val ≤ k →
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl p)) +
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl q)) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl p)) +
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl q))) ∧
      (∀ p q : Fin (k + 1), p.val + q.val ≤ k →
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl ⟨k - p.val, by omega⟩)) +
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl ⟨k - q.val, by omega⟩)) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl p)) +
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl q))) := by
  -- Prove universally in (a, b) simultaneously by strong induction on r so swap gives the 4th conjunct for free!
  suffices hgen : ∀ r : ℕ, ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      (∀ i : Fin a,
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inl i) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inl i)) ∧
      (∀ j : Fin b,
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inr j)) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inr j))) ∧
      (∀ p q : Fin (k + 1), p.val + q.val ≤ k →
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl p)) +
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl q)) ≤
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl p)) +
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl q))) by
    intro r
    have h1 := hgen r a b ha hb
    have h2 := hgen r b a hb ha
    refine ⟨h1.1, h1.2.1, h1.2.2, fun p q hpq => ?_⟩
    have hsw := h2.2.2 p q hpq
    have hsw_rev : ∀ z : Fin (k + 1),
        (triPath_swap a b k) (.inr (.inl ⟨k - z.val, by omega⟩)) = .inr (.inl z) := by
      intro z; change Sum.inr (Sum.inl ⟨k - (k - z.val), _⟩) = Sum.inr (Sum.inl z); congr 2; apply Fin.ext; dsimp only; omega
    have hLp : (adjOp (triPath b a k))^[r] (fun _ => 1) (.inr (.inl p)) =
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl ⟨k - p.val, by omega⟩)) := by
      rw [← hsw_rev p]; exact adjOp_iter_iso (triPath_swap a b k) r (.inr (.inl ⟨k - p.val, by omega⟩))
    have hLq : (adjOp (triPath b a k))^[r] (fun _ => 1) (.inr (.inl q)) =
        (adjOp (triPath a b k))^[r] (fun _ => 1) (.inr (.inl ⟨k - q.val, by omega⟩)) := by
      rw [← hsw_rev q]; exact adjOp_iter_iso (triPath_swap a b k) r (.inr (.inl ⟨k - q.val, by omega⟩))
    have hRp : (adjOp (triStar b a k))^[r] (fun _ => 1) (.inr (.inl p)) =
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl p)) := by
      simpa [triStar_swap] using adjOp_iter_iso (triStar_swap a b k) r (.inr (.inl p))
    have hRq : (adjOp (triStar b a k))^[r] (fun _ => 1) (.inr (.inl q)) =
        (adjOp (triStar a b k))^[r] (fun _ => 1) (.inr (.inl q)) := by
      simpa [triStar_swap] using adjOp_iter_iso (triStar_swap a b k) r (.inr (.inl q))
    omega
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a b ha hb
    let P (m : ℕ) := (adjOp (triPath a b k))^[m] (fun _ => 1)
    let S (m : ℕ) := (adjOp (triStar a b k))^[m] (fun _ => 1)
    have hP_step : ∀ m x, P (m + 1) x = adjOp (triPath a b k) (P m) x :=
      fun m x => congrFun (Function.iterate_succ_apply' (adjOp (triPath a b k)) m (fun _ => 1)) x
    have hS_step : ∀ m x, S (m + 1) x = adjOp (triStar a b k) (S m) x :=
      fun m x => congrFun (Function.iterate_succ_apply' (adjOp (triStar a b k)) m (fun _ => 1)) x
    -- Helper: extract all 4 properties for any m < r
    have hprev : ∀ m < r,
        (∀ i : Fin a, P m (.inl i) ≤ S m (.inl i)) ∧
        (∀ j : Fin b, P m (.inr (.inr j)) ≤ S m (.inr (.inr j))) ∧
        (∀ p q : Fin (k + 1), p.val + q.val ≤ k →
          P m (.inr (.inl p)) + P m (.inr (.inl q)) ≤ S m (.inr (.inl p)) + S m (.inr (.inl q))) ∧
        (∀ p q : Fin (k + 1), p.val + q.val ≤ k →
          P m (.inr (.inl ⟨k - p.val, by omega⟩)) + P m (.inr (.inl ⟨k - q.val, by omega⟩)) ≤
          S m (.inr (.inl p)) + S m (.inr (.inl q))) := by
      intro m hm
      have h1 := ih m hm a b ha hb
      have h2 := ih m hm b a hb ha
      refine ⟨h1.1, h1.2.1, h1.2.2, fun p q hpq => ?_⟩
      have hsw := h2.2.2 p q hpq
      have hsw_rev : ∀ z : Fin (k + 1),
          (triPath_swap a b k) (.inr (.inl ⟨k - z.val, by omega⟩)) = .inr (.inl z) := by
        intro z; change Sum.inr (Sum.inl ⟨k - (k - z.val), _⟩) = Sum.inr (Sum.inl z); congr 2; apply Fin.ext; dsimp only; omega
      have hLp : (adjOp (triPath b a k))^[m] (fun _ => 1) (.inr (.inl p)) =
          P m (.inr (.inl ⟨k - p.val, by omega⟩)) := by
        rw [← hsw_rev p]; exact adjOp_iter_iso (triPath_swap a b k) m (.inr (.inl ⟨k - p.val, by omega⟩))
      have hLq : (adjOp (triPath b a k))^[m] (fun _ => 1) (.inr (.inl q)) =
          P m (.inr (.inl ⟨k - q.val, by omega⟩)) := by
        rw [← hsw_rev q]; exact adjOp_iter_iso (triPath_swap a b k) m (.inr (.inl ⟨k - q.val, by omega⟩))
      have hRp : (adjOp (triStar b a k))^[m] (fun _ => 1) (.inr (.inl p)) = S m (.inr (.inl p)) := by
        simpa [S, triStar_swap] using adjOp_iter_iso (triStar_swap a b k) m (.inr (.inl p))
      have hRq : (adjOp (triStar b a k))^[m] (fun _ => 1) (.inr (.inl q)) = S m (.inr (.inl q)) := by
        simpa [S, triStar_swap] using adjOp_iter_iso (triStar_swap a b k) m (.inr (.inl q))
      omega
    cases r with
    | zero =>
      refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl⟩
    | succ r1 =>
      cases r1 with
      | zero =>
        -- r = 1: degree comparison
        have hP1 : ∀ x, P 1 x = adjOp (triPath a b k) (fun _ => 1) x := fun x => hP_step 0 x
        have hS1 : ∀ x, S 1 x = adjOp (triStar a b k) (fun _ => 1) x := fun x => hS_step 0 x
        refine ⟨?_, ?_, ?_⟩
        · intro i; change P 1 _ ≤ S 1 _; rw [hP1, hS1, adjOp_triPath_inl, adjOp_triStar_inl]
        · intro j; change P 1 _ ≤ S 1 _; rw [hP1, hS1, adjOp_triPath_inr_inr, adjOp_triStar_inr_inr]
        · intro p q hpq
          change P 1 _ + P 1 _ ≤ S 1 _ + S 1 _
          rw [hP1, hP1, hS1, hS1, adjOp_triPath_mid ha hb hk, adjOp_triPath_mid ha hb hk,
            adjOp_triStar_mid ha hb hk, adjOp_triStar_mid ha hb hk]
          split_ifs <;> omega
      | succ r2 =>
        -- r = r2 + 2 ≥ 2
        have hm1 := hprev (r2 + 1) (by omega)
        have hm2 := hprev r2 (by omega)
        have hP_mono : ∀ x, P r2 x ≤ P (r2 + 1) x :=
          fun x => adjOp_iter_mono_step (triPath a b k) (triPath_degree_pos ha hb hk) r2 x
        -- Single-point p'_0 ≥ p_0, p_k from p=q=0
        have hp0_ge : ∀ m < r2 + 2,
            P m (.inr (.inl ⟨0, Nat.succ_pos k⟩)) ≤ S m (.inr (.inl ⟨0, Nat.succ_pos k⟩)) ∧
            P m (.inr (.inl ⟨k, Nat.lt_succ_self k⟩)) ≤ S m (.inr (.inl ⟨0, Nat.succ_pos k⟩)) := by
          intro m hm
          have h := hprev m hm
          have h1 := h.2.2.1 ⟨0, Nat.succ_pos k⟩ ⟨0, Nat.succ_pos k⟩ (by simp)
          have h2 := h.2.2.2 ⟨0, Nat.succ_pos k⟩ ⟨0, Nat.succ_pos k⟩ (by simp)
          simp only [Nat.sub_zero] at h2
          omega
        refine ⟨?_, ?_, ?_⟩
        · -- A vertices
          intro i
          change P (r2 + 2) _ ≤ S (r2 + 2) _
          rw [hP_step, hS_step, adjOp_triPath_inl, adjOp_triStar_inl]
          have h1 : (if h0 : i.val = 0 then P (r2 + 1) (.inr (.inl ⟨0, Nat.succ_pos k⟩))
              else P (r2 + 1) (.inl ⟨i.val - 1, by omega⟩)) ≤
              (if h0 : i.val = 0 then S (r2 + 1) (.inr (.inl ⟨0, Nat.succ_pos k⟩))
              else S (r2 + 1) (.inl ⟨i.val - 1, by omega⟩)) := by
            split_ifs with h0
            · exact (hp0_ge (r2 + 1) (by omega)).1
            · exact hm1.1 _
          have h2 : (if h1' : i.val + 1 < a then P (r2 + 1) (.inl ⟨i.val + 1, h1'⟩) else 0) ≤
              (if h1' : i.val + 1 < a then S (r2 + 1) (.inl ⟨i.val + 1, h1'⟩) else 0) := by
            split_ifs with h1'
            · exact hm1.1 _
            · exact le_rfl
          exact Nat.add_le_add h1 h2
        · -- B vertices
          intro j
          change P (r2 + 2) _ ≤ S (r2 + 2) _
          rw [hP_step, hS_step, adjOp_triPath_inr_inr, adjOp_triStar_inr_inr]
          have h1 : (if h0 : j.val = 0 then P (r2 + 1) (.inr (.inl ⟨k, Nat.lt_succ_self k⟩))
              else P (r2 + 1) (.inr (.inr ⟨j.val - 1, by omega⟩))) ≤
              (if h0 : j.val = 0 then S (r2 + 1) (.inr (.inl ⟨0, Nat.succ_pos k⟩))
              else S (r2 + 1) (.inr (.inr ⟨j.val - 1, by omega⟩))) := by
            split_ifs with h0
            · exact (hp0_ge (r2 + 1) (by omega)).2
            · exact hm1.2.1 _
          have h2 : (if h1' : j.val + 1 < b then P (r2 + 1) (.inr (.inr ⟨j.val + 1, h1'⟩)) else 0) ≤
              (if h1' : j.val + 1 < b then S (r2 + 1) (.inr (.inr ⟨j.val + 1, h1'⟩)) else 0) := by
            split_ifs with h1'
            · exact hm1.2.1 _
            · exact le_rfl
          exact Nat.add_le_add h1 h2
        · -- Mid vertices p, q with p + q ≤ k
          -- WLOG p ≤ q
          suffices hwlog : ∀ p q : Fin (k + 1), p.val ≤ q.val → p.val + q.val ≤ k →
              P (r2 + 2) (.inr (.inl p)) + P (r2 + 2) (.inr (.inl q)) ≤
              S (r2 + 2) (.inr (.inl p)) + S (r2 + 2) (.inr (.inl q)) by
            intro p q hpq
            change P (r2 + 2) _ + P (r2 + 2) _ ≤ S (r2 + 2) _ + S (r2 + 2) _
            rcases le_total p.val q.val with hle | hle
            · exact hwlog p q hle hpq
            · have := hwlog q p hle (by omega); omega
          intro p q hpq_le hpq
          -- Case k = 1
          by_cases hk1 : k = 1
          · subst hk1
            have hp0 : p = ⟨0, by decide⟩ := Fin.ext (by simp; omega)
            rw [hp0]
            by_cases hq0 : q.val = 0
            · have hq0' : q = ⟨0, by decide⟩ := Fin.ext hq0
              rw [hq0']
              -- 2 p'_0(r) ≥ 2 p_0(r)
              suffices h1 : P (r2 + 2) (.inr (.inl ⟨0, by decide⟩)) ≤
                  S (r2 + 2) (.inr (.inl ⟨0, by decide⟩)) by omega
              rw [hP_step, hS_step, adjOp_triPath_mid ha hb (by decide),
                adjOp_triStar_mid ha hb (by decide)]
              simp only [Fin.val_mk, ↓reduceDIte, Nat.zero_ne_one]
              rw [hP_step r2 (.inr (.inl ⟨1, by decide⟩)),
                hS_step r2 (.inr (.inl ⟨1, by decide⟩)),
                adjOp_triPath_mid ha hb (by decide), adjOp_triStar_mid ha hb (by decide)]
              simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self]
              have ha0 := hm1.1 ⟨0, ha⟩
              have hb0 : P r2 (.inr (.inr ⟨0, hb⟩)) ≤ S (r2 + 1) (.inr (.inr ⟨0, hb⟩)) :=
                (hP_mono _).trans (hm1.2.1 ⟨0, hb⟩)
              have hp0_2 := (hp0_ge r2 (by omega)).1
              omega
            · have hq1 : q = ⟨1, by decide⟩ := Fin.ext (by simp; omega)
              rw [hq1]
              rw [hP_step, hP_step, hS_step, hS_step,
                adjOp_triPath_mid ha hb (by decide), adjOp_triPath_mid ha hb (by decide),
                adjOp_triStar_mid ha hb (by decide), adjOp_triStar_mid ha hb (by decide)]
              simp only [Fin.val_mk, ↓reduceDIte, Nat.zero_ne_one, Nat.one_ne_zero, Nat.sub_self, zero_add]
              have ha0 := hm1.1 ⟨0, ha⟩
              have hb0 := hm1.2.1 ⟨0, hb⟩
              have h01 := hm1.2.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp)
              omega
          · -- Case k ≥ 2
            have hk2 : 2 ≤ k := by omega
            -- Subcase 1: p ≥ 1 (so 1 ≤ p ≤ q ≤ k - 1)
            by_cases hp_pos : 1 ≤ p.val
            · have hp_ne0 : p.val ≠ 0 := by omega
              have hq_ne0 : q.val ≠ 0 := by omega
              have hp_nek : p.val ≠ k := by omega
              have hq_nek : q.val ≠ k := by omega
              rw [hP_step, hP_step, hS_step, hS_step,
                adjOp_triPath_mid ha hb hk, adjOp_triPath_mid ha hb hk,
                adjOp_triStar_mid ha hb hk, adjOp_triStar_mid ha hb hk]
              rw [dif_neg hp_ne0, dif_neg hp_nek, dif_neg hq_ne0, dif_neg hq_nek,
                dif_neg hp_ne0, dif_neg hp_nek, dif_neg hq_ne0, dif_neg hq_nek]
              have h1 := hm1.2.2.1 ⟨p.val - 1, by omega⟩ ⟨q.val + 1, by omega⟩
                (by simp only [Fin.val_mk]; omega)
              have h2 := hm1.2.2.1 ⟨p.val + 1, by omega⟩ ⟨q.val - 1, by omega⟩
                (by simp only [Fin.val_mk]; omega)
              omega
            · -- Subcase 2: p = 0
              have hp0 : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext (by change p.val = 0; omega)
              rw [hp0]
              -- Subcase 2a: q = 0
              by_cases hq0 : q.val = 0
              · have hq0' : q = ⟨0, Nat.succ_pos k⟩ := Fin.ext hq0
                rw [hq0']
                rw [hP_step, hS_step, adjOp_triPath_mid ha hb hk, adjOp_triStar_mid ha hb hk]
                simp only [Fin.val_mk, ↓reduceDIte, show (0 : ℕ) ≠ k by omega, zero_add]
                have ha0 := hm1.1 ⟨0, ha⟩
                have hp1 : P (r2 + 1) (.inr (.inl ⟨1, by omega⟩)) ≤
                    S (r2 + 1) (.inr (.inl ⟨1, by omega⟩)) := by
                  have h11 := hm1.2.2.1 ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega)
                  omega
                omega
              -- Subcase 2b: q = 1
              · by_cases hq1 : q.val = 1
                · have hq1' : q = ⟨1, by omega⟩ := Fin.ext hq1
                  rw [hq1']
                  rw [hP_step, hP_step, hS_step, hS_step,
                    adjOp_triPath_mid ha hb hk, adjOp_triPath_mid ha hb hk,
                    adjOp_triStar_mid ha hb hk, adjOp_triStar_mid ha hb hk]
                  simp only [Fin.val_mk, ↓reduceDIte, show (0 : ℕ) ≠ k by omega,
                    Nat.one_ne_zero, show (1 : ℕ) ≠ k by omega, zero_add]
                  have ha0 := hm1.1 ⟨0, ha⟩
                  have hp1 : P (r2 + 1) (.inr (.inl ⟨1, by omega⟩)) ≤
                      S (r2 + 1) (.inr (.inl ⟨1, by omega⟩)) := by
                    have h11 := hm1.2.2.1 ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega)
                    omega
                  have h02 := hm1.2.2.1 ⟨0, Nat.succ_pos k⟩ ⟨2, by omega⟩ (by simp only [Fin.val_mk]; omega)
                  have heq0 : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext rfl
                  have heq2 : (⟨1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
                  have h02' : P (r2 + 1) (.inr (.inl ⟨1 - 1, by omega⟩)) + P (r2 + 1) (.inr (.inl ⟨1 + 1, by omega⟩)) ≤
                      S (r2 + 1) (.inr (.inl ⟨1 - 1, by omega⟩)) + S (r2 + 1) (.inr (.inl ⟨1 + 1, by omega⟩)) := by
                    simpa only [heq0, heq2] using h02
                  omega
                -- Subcase 2c: q = k
                · by_cases hqk : q.val = k
                  · have hqk' : q = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hqk
                    rw [hqk']
                    rw [hP_step, hP_step, hS_step, hS_step,
                      adjOp_triPath_mid ha hb hk, adjOp_triPath_mid ha hb hk,
                      adjOp_triStar_mid ha hb hk, adjOp_triStar_mid ha hb hk]
                    simp only [Fin.val_mk, ↓reduceDIte, show (0 : ℕ) ≠ k by omega,
                      show k ≠ 0 by omega, zero_add]
                    have ha0 := hm1.1 ⟨0, ha⟩
                    have hb0 := hm1.2.1 ⟨0, hb⟩
                    have h1k := hm1.2.2.1 ⟨1, by omega⟩ ⟨k - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
                    omega
                  -- Subcase 2d: q = k - 1 (note k ≥ 3 since q ≠ 0, q ≠ 1, q ≠ k)
                  · by_cases hqk1 : q.val = k - 1
                    · have hk3 : 3 ≤ k := by omega
                      have hqk1' : q = ⟨k - 1, by omega⟩ := Fin.ext hqk1
                      rw [hqk1']
                      -- Expand P(r2+2) and S(r2+2) two steps down to r2 (except b'_0 stays at r2+1)
                      have hP0_2 : P (r2 + 2) (.inr (.inl ⟨0, Nat.succ_pos k⟩)) =
                          (if h1a : 1 < a then P r2 (.inl ⟨1, h1a⟩) else 0) +
                          2 * P r2 (.inr (.inl ⟨0, Nat.succ_pos k⟩)) +
                          P r2 (.inr (.inl ⟨2, by omega⟩)) := by
                        rw [hP_step, adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, show (0 : ℕ) ≠ k by omega, zero_add]
                        rw [hP_step r2 (.inl ⟨0, ha⟩), adjOp_triPath_inl,
                          hP_step r2 (.inr (.inl ⟨1, by omega⟩)), adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, Nat.one_ne_zero, show (1 : ℕ) ≠ k by omega, zero_add]
                        have h0eq : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext rfl
                        have h2eq : (⟨1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
                        rw [h0eq, h2eq]; omega
                      have hS0_2 : S (r2 + 2) (.inr (.inl ⟨0, Nat.succ_pos k⟩)) =
                          (if h1a : 1 < a then S r2 (.inl ⟨1, h1a⟩) else 0) +
                          S (r2 + 1) (.inr (.inr ⟨0, hb⟩)) +
                          2 * S r2 (.inr (.inl ⟨0, Nat.succ_pos k⟩)) +
                          S r2 (.inr (.inl ⟨2, by omega⟩)) := by
                        rw [hS_step, adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte]
                        rw [hS_step r2 (.inl ⟨0, ha⟩), adjOp_triStar_inl,
                          hS_step r2 (.inr (.inl ⟨1, by omega⟩)), adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, Nat.one_ne_zero, show (1 : ℕ) ≠ k by omega, zero_add]
                        have h0eq : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext rfl
                        have h2eq : (⟨1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
                        rw [h0eq, h2eq]; omega
                      have hPk1_2 : P (r2 + 2) (.inr (.inl ⟨k - 1, by omega⟩)) =
                          P r2 (.inr (.inl ⟨k - 3, by omega⟩)) +
                          2 * P r2 (.inr (.inl ⟨k - 1, by omega⟩)) +
                          P r2 (.inr (.inr ⟨0, hb⟩)) := by
                        rw [hP_step, adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, show k - 1 ≠ 0 by omega, show k - 1 ≠ k by omega, ↓reduceDIte]
                        have hm_eq : (⟨k - 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        have hp_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        rw [hm_eq, hp_eq, hP_step r2 (.inr (.inl ⟨k - 2, by omega⟩)), adjOp_triPath_mid ha hb hk,
                          hP_step r2 (.inr (.inl ⟨k, Nat.lt_succ_self k⟩)), adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, show k - 2 ≠ 0 by omega, show k - 2 ≠ k by omega,
                          show k ≠ 0 by omega, ↓reduceDIte]
                        have h3eq : (⟨k - 2 - 1, by omega⟩ : Fin (k + 1)) = ⟨k - 3, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        have h1eq : (⟨k - 2 + 1, by omega⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        rw [h3eq, h1eq]; omega
                      have hSk1_2 : S (r2 + 2) (.inr (.inl ⟨k - 1, by omega⟩)) =
                          S r2 (.inr (.inl ⟨k - 3, by omega⟩)) +
                          2 * S r2 (.inr (.inl ⟨k - 1, by omega⟩)) := by
                        rw [hS_step, adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, show k - 1 ≠ 0 by omega, show k - 1 ≠ k by omega, ↓reduceDIte]
                        have hm_eq : (⟨k - 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        have hp_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        rw [hm_eq, hp_eq, hS_step r2 (.inr (.inl ⟨k - 2, by omega⟩)), adjOp_triStar_mid ha hb hk,
                          hS_step r2 (.inr (.inl ⟨k, Nat.lt_succ_self k⟩)), adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, show k - 2 ≠ 0 by omega, show k - 2 ≠ k by omega,
                          show k ≠ 0 by omega, ↓reduceDIte]
                        have h3eq : (⟨k - 2 - 1, by omega⟩ : Fin (k + 1)) = ⟨k - 3, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        have h1eq : (⟨k - 2 + 1, by omega⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                        rw [h3eq, h1eq]; omega
                      rw [hP0_2, hS0_2, hPk1_2, hSk1_2]
                      have ha1 : (if h1a : 1 < a then P r2 (.inl ⟨1, h1a⟩) else 0) ≤
                          (if h1a : 1 < a then S r2 (.inl ⟨1, h1a⟩) else 0) := by
                        split_ifs with h1a; exact hm2.1 _; exact le_rfl
                      have hb0 : P r2 (.inr (.inr ⟨0, hb⟩)) ≤ S (r2 + 1) (.inr (.inr ⟨0, hb⟩)) :=
                        (hP_mono _).trans (hm1.2.1 ⟨0, hb⟩)
                      have h0k1 := hm2.2.2.1 ⟨0, Nat.succ_pos k⟩ ⟨k - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
                      have h2k3 := hm2.2.2.1 ⟨2, by omega⟩ ⟨k - 3, by omega⟩ (by simp only [Fin.val_mk]; omega)
                      omega
                    -- Subcase 2e: 2 ≤ q ≤ k - 2 (hence k ≥ 4)
                    · have hk4 : 4 ≤ k := by omega
                      have hq2 : 2 ≤ q.val := by omega
                      have hqk2 : q.val ≤ k - 2 := by omega
                      have hP0_2 : P (r2 + 2) (.inr (.inl ⟨0, Nat.succ_pos k⟩)) =
                          (if h1a : 1 < a then P r2 (.inl ⟨1, h1a⟩) else 0) +
                          2 * P r2 (.inr (.inl ⟨0, Nat.succ_pos k⟩)) +
                          P r2 (.inr (.inl ⟨2, by omega⟩)) := by
                        rw [hP_step, adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, show (0 : ℕ) ≠ k by omega, zero_add]
                        rw [hP_step r2 (.inl ⟨0, ha⟩), adjOp_triPath_inl,
                          hP_step r2 (.inr (.inl ⟨1, by omega⟩)), adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, Nat.one_ne_zero, show (1 : ℕ) ≠ k by omega, zero_add]
                        have h0eq : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext rfl
                        have h2eq : (⟨1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
                        rw [h0eq, h2eq]; omega
                      have hS0_2 : S (r2 + 2) (.inr (.inl ⟨0, Nat.succ_pos k⟩)) =
                          (if h1a : 1 < a then S r2 (.inl ⟨1, h1a⟩) else 0) +
                          (if h1b : 1 < b then S r2 (.inr (.inr ⟨1, h1b⟩)) else 0) +
                          3 * S r2 (.inr (.inl ⟨0, Nat.succ_pos k⟩)) +
                          S r2 (.inr (.inl ⟨2, by omega⟩)) := by
                        rw [hS_step, adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte]
                        rw [hS_step r2 (.inl ⟨0, ha⟩), adjOp_triStar_inl,
                          hS_step r2 (.inr (.inr ⟨0, hb⟩)), adjOp_triStar_inr_inr,
                          hS_step r2 (.inr (.inl ⟨1, by omega⟩)), adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, ↓reduceDIte, Nat.one_ne_zero, show (1 : ℕ) ≠ k by omega, zero_add]
                        have h0eq : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext rfl
                        have h2eq : (⟨1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
                        rw [h0eq, h2eq]; omega
                      have hPq_2 : P (r2 + 2) (.inr (.inl q)) =
                          P r2 (.inr (.inl ⟨q.val - 2, by omega⟩)) +
                          2 * P r2 (.inr (.inl q)) +
                          P r2 (.inr (.inl ⟨q.val + 2, by omega⟩)) := by
                        rw [hP_step, adjOp_triPath_mid ha hb hk]
                        rw [dif_neg (show q.val ≠ 0 by omega), dif_neg (show q.val ≠ k by omega)]
                        rw [hP_step r2 (.inr (.inl ⟨q.val - 1, by omega⟩)), adjOp_triPath_mid ha hb hk,
                          hP_step r2 (.inr (.inl ⟨q.val + 1, by omega⟩)), adjOp_triPath_mid ha hb hk]
                        simp only [Fin.val_mk, show q.val - 1 ≠ 0 by omega, show q.val - 1 ≠ k by omega,
                          show q.val + 1 ≠ 0 by omega, show q.val + 1 ≠ k by omega, ↓reduceDIte]
                        have hm2_eq : (⟨q.val - 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨q.val - 2, by omega⟩ := Fin.ext (by simp; omega)
                        have hq_eq1 : (⟨q.val - 1 + 1, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by simp; omega)
                        have hq_eq2 : (⟨q.val + 1 - 1, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by simp)
                        have hp2_eq : (⟨q.val + 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨q.val + 2, by omega⟩ := Fin.ext (by simp)
                        rw [hm2_eq, hq_eq1, hq_eq2, hp2_eq]; omega
                      have hSq_2 : S (r2 + 2) (.inr (.inl q)) =
                          S r2 (.inr (.inl ⟨q.val - 2, by omega⟩)) +
                          2 * S r2 (.inr (.inl q)) +
                          S r2 (.inr (.inl ⟨q.val + 2, by omega⟩)) := by
                        rw [hS_step, adjOp_triStar_mid ha hb hk]
                        rw [dif_neg (show q.val ≠ 0 by omega), dif_neg (show q.val ≠ k by omega)]
                        rw [hS_step r2 (.inr (.inl ⟨q.val - 1, by omega⟩)), adjOp_triStar_mid ha hb hk,
                          hS_step r2 (.inr (.inl ⟨q.val + 1, by omega⟩)), adjOp_triStar_mid ha hb hk]
                        simp only [Fin.val_mk, show q.val - 1 ≠ 0 by omega, show q.val - 1 ≠ k by omega,
                          show q.val + 1 ≠ 0 by omega, show q.val + 1 ≠ k by omega, ↓reduceDIte]
                        have hm2_eq : (⟨q.val - 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨q.val - 2, by omega⟩ := Fin.ext (by simp; omega)
                        have hq_eq1 : (⟨q.val - 1 + 1, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by simp; omega)
                        have hq_eq2 : (⟨q.val + 1 - 1, by omega⟩ : Fin (k + 1)) = q := Fin.ext (by simp)
                        have hp2_eq : (⟨q.val + 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨q.val + 2, by omega⟩ := Fin.ext (by simp)
                        rw [hm2_eq, hq_eq1, hq_eq2, hp2_eq]; omega
                      rw [hP0_2, hS0_2, hPq_2, hSq_2]
                      have ha1 : (if h1a : 1 < a then P r2 (.inl ⟨1, h1a⟩) else 0) ≤
                          (if h1a : 1 < a then S r2 (.inl ⟨1, h1a⟩) else 0) := by
                        split_ifs with h1a; exact hm2.1 _; exact le_rfl
                      have h0q := hm2.2.2.1 ⟨0, Nat.succ_pos k⟩ q (by simp only [Fin.val_mk]; omega)
                      have h0q2 := hm2.2.2.1 ⟨0, Nat.succ_pos k⟩ ⟨q.val + 2, by omega⟩ (by simp only [Fin.val_mk]; omega)
                      have h2qm2 := hm2.2.2.1 ⟨2, by omega⟩ ⟨q.val - 2, by omega⟩ (by simp only [Fin.val_mk]; omega)
                      omega

lemma hom_triStar_path_le_self {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    hom (triStar a b k) (triPath a b k) ≤ hom (triStar a b k) (triStar a b k) := by
  -- Express hom (triStar a b k) G via the center c0 = .inr (.inl 0)
  have hformula : ∀ {β : Type} [Fintype β] (G : SimpleGraph β) [DecidableRel G.Adj],
      hom (triStar a b k) G = ∑ x : β,
        (adjOp G)^[a] (fun _ => 1) x * (adjOp G)^[b] (fun _ => 1) x * (adjOp G)^[k] (fun _ => 1) x := by
    intro β _ G _
    let c0 : TriVert a b k := .inr (.inl ⟨0, Nat.succ_pos k⟩)
    rw [hom_eq_sum_homRoot (triStar a b k) c0 G]
    refine Finset.sum_congr rfl fun x _ => ?_
    -- Bijection: {f : triStar a b k →g G // f c0 = x} ≃ (homRoot path(a+1) 0) × (homRoot path(b+1) 0) × (homRoot path(k+1) 0)
    let heq : {f : triStar a b k →g G // f c0 = x} ≃
        {f : pathG (a + 1) →g G // f ⟨0, Nat.succ_pos a⟩ = x} ×
        {f : pathG (b + 1) →g G // f ⟨0, Nat.succ_pos b⟩ = x} ×
        {f : pathG (k + 1) →g G // f ⟨0, Nat.succ_pos k⟩ = x} :=
      { toFun := fun f =>
          (⟨{ toFun := fun i => if h0 : i.val = 0 then x else f.1 (.inl ⟨i.val - 1, by omega⟩)
              map_rel' := by
                intro u v huv
                simp only [pathG, SimpleGraph.pathGraph_adj] at huv
                by_cases hu : u.val = 0
                · have hv : v.val = 1 := by omega
                  have hv0 : v.val ≠ 0 := by omega
                  simp only [hu, hv0, ↓reduceDIte]
                  have h1 := f.1.map_rel (by simp [triStar, triStarAdj, c0, hv] :
                    (triStar a b k).Adj c0 (.inl ⟨v.val - 1, by omega⟩))
                  rwa [f.2] at h1
                · by_cases hv : v.val = 0
                  · have hu1 : u.val = 1 := by omega
                    simp only [hu, hv, ↓reduceDIte]
                    have h1 := f.1.map_rel (by simp [triStar, triStarAdj, c0, hu1] :
                      (triStar a b k).Adj (.inl ⟨u.val - 1, by omega⟩) c0)
                    rwa [f.2] at h1
                  · simp only [hu, hv, ↓reduceDIte]
                    apply f.1.map_rel; simp only [triStar, triStarAdj, Fin.val_mk]; omega },
            by simp⟩,
           ⟨{ toFun := fun i => if h0 : i.val = 0 then x else f.1 (.inr (.inr ⟨i.val - 1, by omega⟩))
              map_rel' := by
                intro u v huv
                simp only [pathG, SimpleGraph.pathGraph_adj] at huv
                by_cases hu : u.val = 0
                · have hv : v.val = 1 := by omega
                  have hv0 : v.val ≠ 0 := by omega
                  simp only [hu, hv0, ↓reduceDIte]
                  have h1 := f.1.map_rel (by simp [triStar, triStarAdj, c0, hv] :
                    (triStar a b k).Adj c0 (.inr (.inr ⟨v.val - 1, by omega⟩)))
                  rwa [f.2] at h1
                · by_cases hv : v.val = 0
                  · have hu1 : u.val = 1 := by omega
                    simp only [hu, hv, ↓reduceDIte]
                    have h1 := f.1.map_rel (by simp [triStar, triStarAdj, c0, hu1] :
                      (triStar a b k).Adj (.inr (.inr ⟨u.val - 1, by omega⟩)) c0)
                    rwa [f.2] at h1
                  · simp only [hu, hv, ↓reduceDIte]
                    apply f.1.map_rel; simp only [triStar, triStarAdj, Fin.val_mk]; omega },
            by simp⟩,
           ⟨{ toFun := fun i => f.1 (.inr (.inl i))
              map_rel' := fun {u v} huv => f.1.map_rel (by simpa [pathG, SimpleGraph.pathGraph_adj, triStar, triStarAdj] using huv) },
            f.2⟩)
        invFun := fun ⟨fa, fb, fk⟩ =>
          ⟨{ toFun := fun
               | .inl i => fa.1 ⟨i.val + 1, by omega⟩
               | .inr (.inl p) => fk.1 p
               | .inr (.inr j) => fb.1 ⟨j.val + 1, by omega⟩
             map_rel' := by
               intro u v huv
               cases u with
               | inl i => cases v with
                 | inl j => apply fa.1.map_rel; simp only [pathG, SimpleGraph.pathGraph_adj, Fin.val_mk]; simp [triStar, triStarAdj] at huv; omega
                 | inr v => cases v with
                   | inl p =>
                     simp only [triStar, triStarAdj] at huv
                     have hp0 : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext huv.2
                     have hfk_eq : fk.1 p = fa.1 ⟨0, Nat.succ_pos a⟩ := by rw [hp0, fk.2, fa.2]
                     dsimp only; rw [hfk_eq]
                     apply fa.1.map_rel; simp [pathG, SimpleGraph.pathGraph_adj, huv.1]
                   | inr j => simp [triStar, triStarAdj] at huv
               | inr u => cases u with
                 | inl p => cases v with
                   | inl i =>
                     simp only [triStar, triStarAdj] at huv
                     have hp0 : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext huv.2
                     have hfk_eq : fk.1 p = fa.1 ⟨0, Nat.succ_pos a⟩ := by rw [hp0, fk.2, fa.2]
                     dsimp only; rw [hfk_eq]
                     apply fa.1.map_rel; simp [pathG, SimpleGraph.pathGraph_adj, huv.1]
                   | inr v => cases v with
                     | inl q => exact fk.1.map_rel (by simpa [pathG, SimpleGraph.pathGraph_adj, triStar, triStarAdj] using huv)
                     | inr j =>
                       simp only [triStar, triStarAdj] at huv
                       have hp0 : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext huv.1
                       have hfk_eq : fk.1 p = fb.1 ⟨0, Nat.succ_pos b⟩ := by rw [hp0, fk.2, fb.2]
                       dsimp only; rw [hfk_eq]
                       apply fb.1.map_rel; simp [pathG, SimpleGraph.pathGraph_adj, huv.2]
                 | inr i => cases v with
                   | inl j => simp [triStar, triStarAdj] at huv
                   | inr v => cases v with
                     | inl p =>
                       simp only [triStar, triStarAdj] at huv
                       have hp0 : p = ⟨0, Nat.succ_pos k⟩ := Fin.ext huv.1
                       have hfk_eq : fk.1 p = fb.1 ⟨0, Nat.succ_pos b⟩ := by rw [hp0, fk.2, fb.2]
                       dsimp only; rw [hfk_eq]
                       apply fb.1.map_rel; simp [pathG, SimpleGraph.pathGraph_adj, huv.2]
                     | inr j => apply fb.1.map_rel; simp only [pathG, SimpleGraph.pathGraph_adj, Fin.val_mk]; simp [triStar, triStarAdj] at huv; omega },
           fk.2⟩
        left_inv := fun f => by
          apply Subtype.ext; ext v
          cases v with
          | inl i => simp
          | inr v => cases v with | inl p => rfl | inr j => simp
        right_inv := fun ⟨fa, fb, fk⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · apply Subtype.ext; ext i
            by_cases hi : i.val = 0
            · have hi0 : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi
              subst hi0
              change (if h0 : (0 : ℕ) = 0 then x else fa.1 ⟨0 - 1 + 1, by omega⟩) = fa.1 ⟨0, Nat.succ_pos a⟩
              rw [dif_pos rfl, fa.2]
            · change (if h0 : i.val = 0 then x else fa.1 ⟨i.val - 1 + 1, by omega⟩) = fa.1 i
              rw [dif_neg hi]; exact congrArg fa.1 (Fin.ext (by simp only [Fin.val_mk]; omega))
          · apply Subtype.ext; ext i
            by_cases hi : i.val = 0
            · have hi0 : i = ⟨0, Nat.succ_pos b⟩ := Fin.ext hi
              subst hi0
              change (if h0 : (0 : ℕ) = 0 then x else fb.1 ⟨0 - 1 + 1, by omega⟩) = fb.1 ⟨0, Nat.succ_pos b⟩
              rw [dif_pos rfl, fb.2]
            · change (if h0 : i.val = 0 then x else fb.1 ⟨i.val - 1 + 1, by omega⟩) = fb.1 i
              rw [dif_neg hi]; exact congrArg fb.1 (Fin.ext (by simp only [Fin.val_mk]; omega))
          · apply Subtype.ext; ext i; rfl }
    rw [homRoot, Nat.card_congr heq, Nat.card_prod, Nat.card_prod]
    have ha_eq : Nat.card {f : pathG (a + 1) →g G // f ⟨0, Nat.succ_pos a⟩ = x} =
        (adjOp G)^[a] (fun _ => 1) x := by
      rw [← homRoot, homRoot_pathG_zero, RTree.homVec_chain]
    have hb_eq : Nat.card {f : pathG (b + 1) →g G // f ⟨0, Nat.succ_pos b⟩ = x} =
        (adjOp G)^[b] (fun _ => 1) x := by
      rw [← homRoot, homRoot_pathG_zero, RTree.homVec_chain]
    have hk_eq : Nat.card {f : pathG (k + 1) →g G // f ⟨0, Nat.succ_pos k⟩ = x} =
        (adjOp G)^[k] (fun _ => 1) x := by
      rw [← homRoot, homRoot_pathG_zero, RTree.homVec_chain]
    rw [ha_eq, hb_eq, hk_eq, mul_assoc]
  rw [hformula (triPath a b k), hformula (triStar a b k)]
  -- Split sum over TriVert a b k = Fin a ⊕ Fin (k + 1) ⊕ Fin b
  let FP (x : TriVert a b k) :=
    (adjOp (triPath a b k))^[a] (fun _ => 1) x *
    (adjOp (triPath a b k))^[b] (fun _ => 1) x *
    (adjOp (triPath a b k))^[k] (fun _ => 1) x
  let FS (x : TriVert a b k) :=
    (adjOp (triStar a b k))^[a] (fun _ => 1) x *
    (adjOp (triStar a b k))^[b] (fun _ => 1) x *
    (adjOp (triStar a b k))^[k] (fun _ => 1) x
  change ∑ x : TriVert a b k, FP x ≤ ∑ x : TriVert a b k, FS x
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hA := tri_kc_path_ineq ha hb hk a
  have hB := tri_kc_path_ineq ha hb hk b
  have hK := tri_kc_path_ineq ha hb hk k
  have hsumA : ∑ i : Fin a, FP (.inl i) ≤ ∑ i : Fin a, FS (.inl i) :=
    Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul (Nat.mul_le_mul (hA.1 i) (hB.1 i)) (hK.1 i)
  have hsumB : ∑ j : Fin b, FP (.inr (.inr j)) ≤ ∑ j : Fin b, FS (.inr (.inr j)) :=
    Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul (Nat.mul_le_mul (hA.2.1 j) (hB.2.1 j)) (hK.2.1 j)
  have hsumP : ∑ p : Fin (k + 1), FP (.inr (.inl p)) ≤ ∑ p : Fin (k + 1), FS (.inr (.inl p)) := by
    suffices h2 : 2 * ∑ p : Fin (k + 1), FP (.inr (.inl p)) ≤
        2 * ∑ p : Fin (k + 1), FS (.inr (.inl p)) by omega
    have hrev : ∀ f : Fin (k + 1) → ℕ,
        2 * ∑ p : Fin (k + 1), f p = ∑ p : Fin (k + 1), (f p + f ⟨k - p.val, by omega⟩) := by
      intro f
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun p _ => ⟨k - p.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; apply Fin.ext; omega
      · intro q _; exact ⟨⟨k - q.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only [Fin.val_mk]; omega)⟩
      · intro p _; congr 1; apply Fin.ext; simp only [Fin.val_mk]; have := p.isLt; omega
    rw [hrev (fun p => FP (.inr (.inl p))), hrev (fun p => FS (.inr (.inl p)))]
    refine Finset.sum_le_sum fun p _ => ?_
    -- WLOG p ≤ k - p by swapping p and k - p
    have hpair : ∀ q : Fin (k + 1), 2 * q.val ≤ k →
        FP (.inr (.inl q)) + FP (.inr (.inl ⟨k - q.val, by omega⟩)) ≤
        FS (.inr (.inl q)) + FS (.inr (.inl ⟨k - q.val, by omega⟩)) := by
      intro q hq
      have hq_lt := q.isLt
      let qr : Fin (k + 1) := ⟨k - q.val, by omega⟩
      have hsum_q : q.val + qr.val ≤ k := by simp only [qr, Fin.val_mk]; omega
      have h1a : (adjOp (triPath a b k))^[a] (fun _ => 1) (.inr (.inl q)) ≤
          (adjOp (triStar a b k))^[a] (fun _ => 1) (.inr (.inl q)) := by
        have := hA.2.2.1 q q (by omega); omega
      have h2a : (adjOp (triPath a b k))^[a] (fun _ => 1) (.inr (.inl qr)) ≤
          (adjOp (triStar a b k))^[a] (fun _ => 1) (.inr (.inl q)) := by
        dsimp only [qr]; have := hA.2.2.2 q q (by omega); omega
      have h3a := hA.2.2.1 q qr hsum_q
      have h1b : (adjOp (triPath a b k))^[b] (fun _ => 1) (.inr (.inl q)) ≤
          (adjOp (triStar a b k))^[b] (fun _ => 1) (.inr (.inl q)) := by
        have := hB.2.2.1 q q (by omega); omega
      have h2b : (adjOp (triPath a b k))^[b] (fun _ => 1) (.inr (.inl qr)) ≤
          (adjOp (triStar a b k))^[b] (fun _ => 1) (.inr (.inl q)) := by
        dsimp only [qr]; have := hB.2.2.2 q q (by omega); omega
      have h3b := hB.2.2.1 q qr hsum_q
      have h1k : (adjOp (triPath a b k))^[k] (fun _ => 1) (.inr (.inl q)) ≤
          (adjOp (triStar a b k))^[k] (fun _ => 1) (.inr (.inl q)) := by
        have := hK.2.2.1 q q (by omega); omega
      have h2k : (adjOp (triPath a b k))^[k] (fun _ => 1) (.inr (.inl qr)) ≤
          (adjOp (triStar a b k))^[k] (fun _ => 1) (.inr (.inl q)) := by
        dsimp only [qr]; have := hK.2.2.2 q q (by omega); omega
      have h3k := hK.2.2.1 q qr hsum_q
      have hf1 := funny_mul _ _ _ _ _ _ _ _ h1a h2a h1b h2b h3a h3b
      have hf2 := funny_mul _ _ _ _ _ _ _ _ hf1.1 hf1.2.1 h1k h2k hf1.2.2 h3k
      exact hf2.2.2
    by_cases hle : 2 * p.val ≤ k
    · exact hpair p hle
    · have hp_lt := p.isLt
      let q : Fin (k + 1) := ⟨k - p.val, by omega⟩
      have hq : 2 * q.val ≤ k := by simp only [q, Fin.val_mk]; omega
      have h := hpair q hq
      have hqr : (⟨k - q.val, by omega⟩ : Fin (k + 1)) = p := Fin.ext (by simp only [q, Fin.val_mk]; omega)
      rw [hqr] at h
      dsimp only [q] at h
      omega
  omega

open Classical in
lemma treeComp_degree_root {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {r u : α} (hru : T.Adj r u) :
    (T.induce (treeComp hT r u)).degree ⟨u, self_mem_treeComp hT hru⟩ + 1 = T.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S := ((T.induce (treeComp hT r u)).neighborFinset ⟨u, self_mem_treeComp hT hru⟩).image Subtype.val
  have hcardS : S.card = ((T.induce (treeComp hT r u)).neighborFinset ⟨u, self_mem_treeComp hT hru⟩).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hr_not : r ∉ S := by
    intro hr
    rcases Finset.mem_image.mp hr with ⟨w, _, hw⟩
    have hmem := w.2; rw [hw] at hmem
    exact root_not_mem_treeComp hT r u hmem
  have hset : T.neighborFinset u = insert r S := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, S, Finset.mem_image]
    constructor
    · intro huw
      by_cases hwr : w = r
      · left; exact hwr
      · right
        have hw_mem : w ∈ treeComp hT r u := by
          rcases exists_unique_treeComp hT hwr with ⟨u', ⟨hu', hwu'⟩, _⟩
          by_cases heq : u' = u
          · exact heq ▸ hwu'
          · exact absurd huw (treeComp_no_cross_edge hT hru hu' (Ne.symm heq) (self_mem_treeComp hT hru) hwu')
        exact ⟨⟨w, hw_mem⟩, huw, rfl⟩
    · rintro (rfl | ⟨w', hw', rfl⟩)
      · exact hru.symm
      · exact hw'
  rw [hset, Finset.card_insert_of_notMem hr_not, hcardS, add_comm]

-- Structural classification: a tree with ≤ 2 leaves is a path; with 3 leaves is triStar a b k
lemma tree_deg_le_two_iso_path {α : Type} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v : α, T.degree v ≤ 2) {r : α} (hr : T.degree r ≤ 1) :
    Nonempty ({e : T ≃g pathG (Fintype.card α) // e r = ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩}) := by
  classical
  -- Induct on Fintype.card α
  suffices hgen : ∀ m : ℕ, ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
      (H : SimpleGraph γ) [DecidableRel H.Adj] (hH : H.IsTree) (hm : Fintype.card γ = m),
      (∀ v : γ, H.degree v ≤ 2) → ∀ r : γ, H.degree r ≤ 1 →
      Nonempty ({e : H ≃g pathG m // e r = ⟨0, by rw [← hm]; exact Fintype.card_pos_iff.mpr hH.connected.nonempty⟩}) by
    exact hgen (Fintype.card α) T hT rfl hdeg r hr
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro γ _ _ H _ hH hm hdeg r hr
    have hm1 : 1 ≤ m := by rw [← hm]; exact Fintype.card_pos_iff.mpr hH.connected.nonempty
    by_cases hr0 : H.degree r = 0
    · have hm_eq : m = 1 := by
        have huniq : ∀ x : γ, x = r := by
          intro x
          cases hw : treePath hH r x with
          | nil => rfl
          | @cons _ u _ hru _ =>
            exfalso
            have : 1 ≤ H.degree r := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H r u).mpr hru⟩
            omega
        rw [← hm, Fintype.card_eq_one_iff]; exact ⟨r, huniq⟩
      subst hm_eq
      refine ⟨⟨{ toFun := fun _ => ⟨0, by decide⟩
                 invFun := fun _ => r
                 left_inv := fun x => by
                   cases hw : treePath hH r x with
                   | nil => rfl
                   | @cons _ u _ hru _ =>
                     exfalso
                     have : 1 ≤ H.degree r := by
                       rw [← SimpleGraph.card_neighborFinset_eq_degree]
                       exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H r u).mpr hru⟩
                     omega
                 right_inv := fun i => by fin_cases i; rfl
                 map_rel_iff' := by
                   intro x y
                   have hx : x = r := by
                     cases hw : treePath hH r x with
                     | nil => rfl
                     | @cons _ u _ hru _ =>
                       exfalso
                       have : 1 ≤ H.degree r := by
                         rw [← SimpleGraph.card_neighborFinset_eq_degree]
                         exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H r u).mpr hru⟩
                       omega
                   have hy : y = r := by
                     cases hw : treePath hH r y with
                     | nil => rfl
                     | @cons _ u _ hru _ =>
                       exfalso
                       have : 1 ≤ H.degree r := by
                         rw [← SimpleGraph.card_neighborFinset_eq_degree]
                         exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H r u).mpr hru⟩
                       omega
                   subst hx hy
                   simp [pathG, SimpleGraph.pathGraph_adj] }, rfl⟩⟩
    · have hr1 : H.degree r = 1 := by omega
      have hcard1 : (H.neighborFinset r).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_set⟩
      have hru : H.Adj r u := (SimpleGraph.mem_neighborFinset H r u).mp (by rw [hu_set]; simp)
      have hcomp_all : ∀ x : γ, x ≠ r → x ∈ treeComp hH r u := by
        intro x hxr
        rcases exists_unique_treeComp hH hxr with ⟨u', ⟨hu'_adj, hx_in⟩, _⟩
        have hu'_mem : u' ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r u').mpr hu'_adj
        rw [hu_set, Finset.mem_singleton] at hu'_mem
        rwa [← hu'_mem]
      let H' := H.induce (treeComp hH r u)
      have hH' : H'.IsTree := treeComp_isTree hH hru
      have hu_mem : u ∈ treeComp hH r u := self_mem_treeComp hH hru
      have hcard' : Fintype.card (treeComp hH r u) = m - 1 := by
        have hbij : (treeComp hH r u) ≃ {x : γ // x ≠ r} :=
          { toFun := fun ⟨x, hx⟩ => ⟨x, fun h => root_not_mem_treeComp hH r u (h ▸ hx)⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, hcomp_all x hx⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]
      have hm2 : 2 ≤ m := by
        have := Fintype.card_pos_iff.mpr hH'.connected.nonempty; omega
      have hdeg' : ∀ w : treeComp hH r u, H'.degree w ≤ 2 := by
        intro w
        by_cases hwu : w.1 = u
        · have hroot := treeComp_degree_root hH hru
          have hw_eq : w = ⟨u, hu_mem⟩ := Subtype.ext hwu
          rw [hw_eq]; have := hdeg u; dsimp only [H']; omega
        · rw [treeComp_degree_eq hH hru w hwu]; exact hdeg w.1
      have hdu' : H'.degree ⟨u, hu_mem⟩ ≤ 1 := by
        have hroot := treeComp_degree_root hH hru; have := hdeg u; dsimp only [H']; omega
      rcases ih (m - 1) (by omega) H' hH' hcard' hdeg' ⟨u, hu_mem⟩ hdu' with ⟨⟨e', he'⟩⟩
      let e_equiv : γ ≃ Fin m :=
        { toFun := fun x =>
            if hx : x = r then ⟨0, hm1⟩
            else ⟨(e' ⟨x, hcomp_all x hx⟩).val + 1, by have := (e' ⟨x, hcomp_all x hx⟩).isLt; omega⟩
          invFun := fun i =>
            if hi : i.val = 0 then r
            else (e'.symm ⟨i.val - 1, by omega⟩).1
          left_inv := fun x => by
            by_cases hx : x = r
            · simp [hx]
            · simp only [hx, ↓reduceDIte, Fin.val_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false]
              have heq : (⟨(e' ⟨x, hcomp_all x hx⟩).val + 1 - 1, by omega⟩ : Fin (m - 1)) =
                  e' ⟨x, hcomp_all x hx⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
              rw [heq]; simp
          right_inv := fun i => by
            by_cases hi : i.val = 0
            · simp only [hi, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_mk]; omega
            · have hne : (e'.symm ⟨i.val - 1, by omega⟩).1 ≠ r :=
                fun h => by have hmem := (e'.symm ⟨i.val - 1, by omega⟩).2; rw [h] at hmem; exact root_not_mem_treeComp hH r u hmem
              simp only [hi, hne, ↓reduceDIte]
              have hsub : (⟨(e'.symm ⟨i.val - 1, by omega⟩).1, hcomp_all _ hne⟩ : treeComp hH r u) =
                  e'.symm ⟨i.val - 1, by omega⟩ := Subtype.ext rfl
              have hval : (e' ⟨(e'.symm ⟨i.val - 1, by omega⟩).1, hcomp_all _ hne⟩).val = i.val - 1 := by
                rw [hsub, e'.apply_symm_apply]
              apply Fin.ext; simp only [Fin.val_mk, hval]; omega }
      refine ⟨⟨{ toEquiv := e_equiv
                 map_rel_iff' := by
                   intro x y
                   dsimp only [e_equiv, Equiv.coe_fn_mk]
                   by_cases hx : x = r
                   · subst x
                     by_cases hy : y = r
                     · subst y; simp [pathG, SimpleGraph.pathGraph_adj]
                     · simp only [↓reduceDIte, hy, pathG, SimpleGraph.pathGraph_adj, Fin.val_mk]
                       constructor
                       · intro h
                         have he0 : e' ⟨y, hcomp_all y hy⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                         have hyu : (⟨y, hcomp_all y hy⟩ : treeComp hH r u) = ⟨u, hu_mem⟩ :=
                           e'.injective (he0.trans he'.symm)
                         have hyu' : y = u := congrArg Subtype.val hyu
                         subst y; exact hru
                       · intro hry
                         have hy_mem : y ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r y).mpr hry
                         rw [hu_set, Finset.mem_singleton] at hy_mem
                         subst y
                         have hsub : (⟨u, hcomp_all u hy⟩ : treeComp hH r u) = ⟨u, hu_mem⟩ := Subtype.ext rfl
                         rw [hsub, he']; simp
                   · by_cases hy : y = r
                     · subst y
                       simp only [hx, ↓reduceDIte, pathG, SimpleGraph.pathGraph_adj, Fin.val_mk]
                       constructor
                       · intro h
                         have he0 : e' ⟨x, hcomp_all x hx⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                         have hxu : (⟨x, hcomp_all x hx⟩ : treeComp hH r u) = ⟨u, hu_mem⟩ :=
                           e'.injective (he0.trans he'.symm)
                         have hxu' : x = u := congrArg Subtype.val hxu
                         subst x; exact hru.symm
                       · intro hxr
                         have hx_mem : x ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r x).mpr hxr.symm
                         rw [hu_set, Finset.mem_singleton] at hx_mem
                         subst x
                         have hsub : (⟨u, hcomp_all u hx⟩ : treeComp hH r u) = ⟨u, hu_mem⟩ := Subtype.ext rfl
                         rw [hsub, he']; simp
                     · simp only [hx, hy, ↓reduceDIte, pathG, SimpleGraph.pathGraph_adj, Fin.val_mk]
                       have hiff := e'.map_rel_iff (a := ⟨x, hcomp_all x hx⟩) (b := ⟨y, hcomp_all y hy⟩)
                       simp only [pathG, SimpleGraph.pathGraph_adj] at hiff
                       constructor
                       · intro h; exact hiff.mp (by omega)
                       · intro h; have := hiff.mpr h; omega }, by simp [e_equiv]⟩⟩

lemma isTree_two_leaves_iso_path {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree)
    (hlv : (Finset.univ.filter fun v : Fin n => T.degree v = 1).card ≤ 2) :
    Nonempty (T ≃g pathG n) := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hedge := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  have hdeg_pos : ∀ v : Fin n, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    rcases hne with ⟨w, hw⟩
    cases hp : treePath hT v w with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr hvu⟩
  -- Leaf count identity: #{deg = 1} = 2 + ∑_{deg ≥ 3} (deg - 2)
  have hdeg_sum_Z : ∑ v : Fin n, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ v : Fin n, (T.degree v : ℤ)) = 2 * ((n : ℤ) - 1) := by
      have : ∑ v : Fin n, T.degree v = 2 * (n - 1) := by omega
      have hcast : ((∑ v : Fin n, T.degree v : ℕ) : ℤ) = ((2 * (n - 1) : ℕ) : ℤ) := congrArg Nat.cast this
      push_cast at hcast
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hn1] at hcast; exact hcast
    linarith
  have hleaves_ge : ∀ v : Fin n, T.degree v ≤ 2 := by
    by_contra h
    push Not at h
    rcases h with ⟨v0, hv0⟩
    -- Partition Finset.univ into L (deg = 1) and R (deg ≥ 2)
    let L := Finset.univ.filter fun v : Fin n => T.degree v = 1
    let R := Finset.univ.filter fun v : Fin n => 2 ≤ T.degree v
    have hpart : ∑ v : Fin n, ((T.degree v : ℤ) - 2) =
        (∑ v ∈ L, ((T.degree v : ℤ) - 2)) + ∑ v ∈ R, ((T.degree v : ℤ) - 2) := by
      rw [← Finset.sum_union]
      · congr 1; ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        have := hdeg_pos v; omega
      · rw [Finset.disjoint_left]; intro v h1 h2
        simp only [L, R, Finset.mem_filter] at h1 h2; omega
    have hL_sum : ∑ v ∈ L, ((T.degree v : ℤ) - 2) = -(L.card : ℤ) := by
      have : ∀ v ∈ L, ((T.degree v : ℤ) - 2) = -1 := fun v hv => by
        have := (Finset.mem_filter.mp hv).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have hR_sum : 1 ≤ ∑ v ∈ R, ((T.degree v : ℤ) - 2) := by
      have hv0R : v0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [← Finset.add_sum_erase _ _ hv0R]
      have hrest : 0 ≤ ∑ v ∈ R.erase v0, ((T.degree v : ℤ) - 2) :=
        Finset.sum_nonneg fun v hv => by
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2; omega
      omega
    have hL_le : (L.card : ℤ) ≤ 2 := by exact_mod_cast hlv
    linarith
  -- Must have at least one leaf
  have hex_leaf : ∃ r : Fin n, T.degree r = 1 := by
    by_contra h
    push Not at h
    have hall2 : ∀ v : Fin n, 2 ≤ T.degree v := fun v => by have := hdeg_pos v; have := h v; omega
    have hsum_ge : 0 ≤ ∑ v : Fin n, ((T.degree v : ℤ) - 2) :=
      Finset.sum_nonneg fun v _ => by have := hall2 v; omega
    linarith
  rcases hex_leaf with ⟨r, hr⟩
  rcases tree_deg_le_two_iso_path hT hleaves_ge (le_of_eq hr) with ⟨⟨e, _⟩⟩
  rw [Fintype.card_fin] at e
  exact ⟨e⟩

lemma isTree_three_leaves_iso_triStar {n : ℕ} (hn : 4 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree)
    (hlv : (Finset.univ.filter fun v : Fin n => T.degree v = 1).card = 3) :
    ∃ a b k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ k ∧ a + b + k + 1 = n ∧
      Nonempty (T ≃g triStar a b k) := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hedge := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  have hdeg_pos : ∀ v : Fin n, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    rcases hne with ⟨w, hw⟩
    cases hp : treePath hT v w with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr hvu⟩
  have hdeg_sum_Z : ∑ v : Fin n, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ v : Fin n, (T.degree v : ℤ)) = 2 * ((n : ℤ) - 1) := by
      have : ∑ v : Fin n, T.degree v = 2 * (n - 1) := by omega
      have hcast : ((∑ v : Fin n, T.degree v : ℕ) : ℤ) = ((2 * (n - 1) : ℕ) : ℤ) := congrArg Nat.cast this
      push_cast at hcast
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hn1] at hcast; exact hcast
    linarith
  -- ∑_{deg ≥ 2} (deg - 2) = 1, so unique vertex c of degree 3 and all others have degree ≤ 2
  let L := Finset.univ.filter fun v : Fin n => T.degree v = 1
  let R := Finset.univ.filter fun v : Fin n => 2 ≤ T.degree v
  have hR_sum : ∑ v ∈ R, ((T.degree v : ℤ) - 2) = 1 := by
    have hpart : ∑ v : Fin n, ((T.degree v : ℤ) - 2) =
        (∑ v ∈ L, ((T.degree v : ℤ) - 2)) + ∑ v ∈ R, ((T.degree v : ℤ) - 2) := by
      rw [← Finset.sum_union]
      · congr 1; ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        have := hdeg_pos v; omega
      · rw [Finset.disjoint_left]; intro v h1 h2
        simp only [L, R, Finset.mem_filter] at h1 h2; omega
    have hL_sum : ∑ v ∈ L, ((T.degree v : ℤ) - 2) = -3 := by
      have : ∀ v ∈ L, ((T.degree v : ℤ) - 2) = -1 := fun v hv => by
        have := (Finset.mem_filter.mp hv).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, hlv]; norm_num
    linarith
  have hex_c : ∃ c : Fin n, T.degree c = 3 ∧ ∀ v : Fin n, v ≠ c → T.degree v ≤ 2 := by
    have hge3 : ∃ c ∈ R, 3 ≤ T.degree c := by
      by_contra h
      push Not at h
      have h0 : ∑ v ∈ R, ((T.degree v : ℤ) - 2) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have h1 := (Finset.mem_filter.mp hv).2
          have h2 := h v hv
          omega
      omega
    rcases hge3 with ⟨c, hcR, hc3⟩
    have hsplit := Finset.add_sum_erase R (fun v => ((T.degree v : ℤ) - 2)) hcR
    have hrest_nn : 0 ≤ ∑ v ∈ R.erase c, ((T.degree v : ℤ) - 2) :=
      Finset.sum_nonneg fun v hv => by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2; omega
    have hc_eq3 : T.degree c = 3 := by omega
    have hrest_zero : ∑ v ∈ R.erase c, ((T.degree v : ℤ) - 2) = 0 := by omega
    refine ⟨c, hc_eq3, fun v hvc => ?_⟩
    by_cases hv2 : 2 ≤ T.degree v
    · have hvR : v ∈ R.erase c := Finset.mem_erase.mpr ⟨hvc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w hw => by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2; omega).mp hrest_zero v hvR
      omega
    · omega
  rcases hex_c with ⟨c, hc3, hdeg_other⟩
  have hncard : (T.neighborFinset c).card = 3 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Finset.card_eq_three.mp hncard with ⟨u1, u2, u3, h12, h13, h23, hset_c⟩
  have hcu1 : T.Adj c u1 := (SimpleGraph.mem_neighborFinset T c u1).mp (by rw [hset_c]; simp)
  have hcu2 : T.Adj c u2 := (SimpleGraph.mem_neighborFinset T c u2).mp (by rw [hset_c]; simp)
  have hcu3 : T.Adj c u3 := (SimpleGraph.mem_neighborFinset T c u3).mp (by rw [hset_c]; simp)
  -- Each of the 3 treeComps is a path starting at u_i
  have hcomp_path : ∀ u : Fin n, (hcu : T.Adj c u) →
      Nonempty ({e : T.induce (treeComp hT c u) ≃g pathG (Fintype.card (treeComp hT c u)) //
        e ⟨u, self_mem_treeComp hT hcu⟩ =
          ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu).connected.nonempty⟩}) := by
    intro u hcu
    have hT' := treeComp_isTree hT hcu
    have hdu : (T.induce (treeComp hT c u)).degree ⟨u, self_mem_treeComp hT hcu⟩ ≤ 1 := by
      have hroot := treeComp_degree_root hT hcu; have := hdeg_other u hcu.ne.symm; omega
    have hdw : ∀ w : treeComp hT c u, (T.induce (treeComp hT c u)).degree w ≤ 2 := by
      intro w
      by_cases hwu : w.1 = u
      · have hw_eq : w = ⟨u, self_mem_treeComp hT hcu⟩ := Subtype.ext hwu
        rw [hw_eq]; omega
      · rw [treeComp_degree_eq hT hcu w hwu]
        exact hdeg_other w.1 (fun h => by have hmem := w.2; rw [h] at hmem; exact root_not_mem_treeComp hT c u hmem)
    exact tree_deg_le_two_iso_path hT' hdw hdu
  rcases hcomp_path u1 hcu1 with ⟨⟨e1, he1⟩⟩
  rcases hcomp_path u2 hcu2 with ⟨⟨e2, he2⟩⟩
  rcases hcomp_path u3 hcu3 with ⟨⟨e3, he3⟩⟩
  let a := Fintype.card (treeComp hT c u1)
  let b := Fintype.card (treeComp hT c u2)
  let k := Fintype.card (treeComp hT c u3)
  have ha : 1 ≤ a := Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu1).connected.nonempty
  have hb : 1 ≤ b := Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu2).connected.nonempty
  have hk : 1 ≤ k := Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu3).connected.nonempty
  -- Disjointness & partition of Fin n into {c}, C1, C2, C3
  have hpart_x : ∀ x : Fin n, x ≠ c →
      x ∈ treeComp hT c u1 ∨ x ∈ treeComp hT c u2 ∨ x ∈ treeComp hT c u3 := by
    intro x hxc
    rcases exists_unique_treeComp hT hxc with ⟨u, ⟨hcu, hx⟩, _⟩
    have hu_in : u ∈ T.neighborFinset c := (SimpleGraph.mem_neighborFinset T c u).mpr hcu
    rw [hset_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hdisj : ∀ {v1 v2 : Fin n} (hv1 : T.Adj c v1) (hv2 : T.Adj c v2), v1 ≠ v2 →
      ∀ x, x ∈ treeComp hT c v1 → x ∉ treeComp hT c v2 := by
    intro v1 v2 hv1 hv2 hne x hx1 hx2
    have hxc : x ≠ c := fun h => root_not_mem_treeComp hT c v1 (h ▸ hx1)
    rcases exists_unique_treeComp hT hxc with ⟨u0, _, huniq⟩
    exact hne ((huniq v1 ⟨hv1, hx1⟩).trans (huniq v2 ⟨hv2, hx2⟩).symm)
  -- Build isomorphism T ≃g triStar a b k
  let e_equiv : Fin n ≃ TriVert a b k :=
    { toFun := fun x =>
        if h1 : x ∈ treeComp hT c u1 then .inl (e1 ⟨x, h1⟩)
        else if h2 : x ∈ treeComp hT c u2 then .inr (.inr (e2 ⟨x, h2⟩))
        else if h3 : x ∈ treeComp hT c u3 then
          .inr (.inl ⟨(e3 ⟨x, h3⟩).val + 1, by have := (e3 ⟨x, h3⟩).isLt; omega⟩)
        else .inr (.inl ⟨0, Nat.succ_pos k⟩)
      invFun := fun
        | .inl i => (e1.symm i).1
        | .inr (.inl p) =>
            if hp : p.val = 0 then c
            else (e3.symm ⟨p.val - 1, by omega⟩).1
        | .inr (.inr j) => (e2.symm j).1
      left_inv := fun x => by
        by_cases h1 : x ∈ treeComp hT c u1
        · simp only [h1, ↓reduceDIte, RelIso.symm_apply_apply]
        · by_cases h2 : x ∈ treeComp hT c u2
          · simp only [h1, h2, ↓reduceDIte, RelIso.symm_apply_apply]
          · by_cases h3 : x ∈ treeComp hT c u3
            · simp only [h1, h2, h3, ↓reduceDIte, Fin.val_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false]
              have heq : (⟨(e3 ⟨x, h3⟩).val + 1 - 1, by omega⟩ : Fin k) = e3 ⟨x, h3⟩ :=
                Fin.ext (by simp only [Fin.val_mk]; omega)
              rw [heq]; simp
            · have hxc : x = c := by
                by_contra hne; rcases hpart_x x hne with h | h | h <;> contradiction
              subst hxc; simp [h1, h2, h3]
      right_inv := fun v => by
        cases v with
        | inl i =>
          have h1 : (e1.symm i).1 ∈ treeComp hT c u1 := (e1.symm i).2
          simp only [h1, ↓reduceDIte, Sum.inl.injEq]
          exact e1.apply_symm_apply i
        | inr v => cases v with
          | inl p =>
            by_cases hp : p.val = 0
            · have hc1 : c ∉ treeComp hT c u1 := root_not_mem_treeComp hT c u1
              have hc2 : c ∉ treeComp hT c u2 := root_not_mem_treeComp hT c u2
              have hc3 : c ∉ treeComp hT c u3 := root_not_mem_treeComp hT c u3
              simp only [hp, ↓reduceDIte, hc1, hc2, hc3, Sum.inr.injEq, Sum.inl.injEq]
              apply Fin.ext; simp only [Fin.val_mk]; omega
            · have h3 : (e3.symm ⟨p.val - 1, by omega⟩).1 ∈ treeComp hT c u3 :=
                (e3.symm ⟨p.val - 1, by omega⟩).2
              have h1 : (e3.symm ⟨p.val - 1, by omega⟩).1 ∉ treeComp hT c u1 :=
                fun h => hdisj hcu1 hcu3 h13 _ h h3
              have h2 : (e3.symm ⟨p.val - 1, by omega⟩).1 ∉ treeComp hT c u2 :=
                fun h => hdisj hcu2 hcu3 h23 _ h h3
              simp only [hp, h1, h2, h3, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq]
              have hsub : (⟨(e3.symm ⟨p.val - 1, by omega⟩).1, h3⟩ : treeComp hT c u3) =
                  e3.symm ⟨p.val - 1, by omega⟩ := Subtype.ext rfl
              have hval : (e3 ⟨(e3.symm ⟨p.val - 1, by omega⟩).1, h3⟩).val = p.val - 1 := by
                rw [hsub, e3.apply_symm_apply]
              apply Fin.ext; simp only [Fin.val_mk, hval]; omega
          | inr j =>
            have h2 : (e2.symm j).1 ∈ treeComp hT c u2 := (e2.symm j).2
            have h1 : (e2.symm j).1 ∉ treeComp hT c u1 :=
              fun h => hdisj hcu1 hcu2 h12 _ h h2
            simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq]
            exact e2.apply_symm_apply j }
  let iso : T ≃g triStar a b k :=
    { toEquiv := e_equiv
      map_rel_iff' := by
        intro x y
        dsimp only [e_equiv, Equiv.coe_fn_mk]
        have hroot_u : ∀ (u : Fin n) (hcu : T.Adj c u) (e : T.induce (treeComp hT c u) ≃g pathG (Fintype.card (treeComp hT c u)))
            (he : e ⟨u, self_mem_treeComp hT hcu⟩ = ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu).connected.nonempty⟩)
            (z : Fin n) (hz : z ∈ treeComp hT c u),
            (e ⟨z, hz⟩).val = 0 ↔ T.Adj c z := by
          intro u hcu e he z hz
          constructor
          · intro h0
            have heq : (⟨z, hz⟩ : treeComp hT c u) = ⟨u, self_mem_treeComp hT hcu⟩ :=
              e.injective ((Fin.ext h0).trans he.symm)
            have hzu : z = u := congrArg Subtype.val heq
            subst hzu; exact hcu
          · intro hcz
            have hzu : z = u := treeComp_adj_root_eq hT hcu hz hcz
            have heq : (⟨z, hz⟩ : treeComp hT c u) = ⟨u, self_mem_treeComp hT hcu⟩ := Subtype.ext hzu
            have heq2 : e ⟨z, hz⟩ = ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hcu).connected.nonempty⟩ := by
              rw [heq, he]
            rw [heq2]
        by_cases hx1 : x ∈ treeComp hT c u1
        · by_cases hy1 : y ∈ treeComp hT c u1
          · simp only [hx1, hy1, ↓reduceDIte]
            simpa [triStar, triStarAdj, pathG, SimpleGraph.pathGraph_adj] using
              e1.map_rel_iff (a := ⟨x, hx1⟩) (b := ⟨y, hy1⟩)
          · by_cases hy2 : y ∈ treeComp hT c u2
            · simp only [hx1, hy1, hy2, ↓reduceDIte, triStar, triStarAdj, false_iff]
              exact fun hxy => treeComp_no_cross_edge hT hcu1 hcu2 h12 hx1 hy2 hxy
            · by_cases hy3 : y ∈ treeComp hT c u3
              · simp only [hx1, hy1, hy2, hy3, ↓reduceDIte, triStar, triStarAdj, Fin.val_mk,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_iff]
                exact fun hxy => treeComp_no_cross_edge hT hcu1 hcu3 h13 hx1 hy3 hxy
              · have hyc : y = c := by by_contra hne; rcases hpart_x y hne with h | h | h <;> contradiction
                subst y
                simp only [hx1, hy1, hy2, hy3, ↓reduceDIte]
                change ((e1 ⟨x, hx1⟩).val = 0 ∧ (0 : ℕ) = 0) ↔ T.Adj x c
                simp only [and_true, hroot_u u1 hcu1 e1 he1 x hx1]
                exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
        · by_cases hx2 : x ∈ treeComp hT c u2
          · by_cases hy1 : y ∈ treeComp hT c u1
            · simp only [hx1, hx2, hy1, ↓reduceDIte, triStar, triStarAdj, false_iff]
              exact fun hxy => treeComp_no_cross_edge hT hcu2 hcu1 h12.symm hx2 hy1 hxy
            · by_cases hy2 : y ∈ treeComp hT c u2
              · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte]
                simpa [triStar, triStarAdj, pathG, SimpleGraph.pathGraph_adj] using
                  e2.map_rel_iff (a := ⟨x, hx2⟩) (b := ⟨y, hy2⟩)
              · by_cases hy3 : y ∈ treeComp hT c u3
                · simp only [hx1, hx2, hy1, hy2, hy3, ↓reduceDIte, triStar, triStarAdj, Fin.val_mk,
                    Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_iff]
                  exact fun hxy => treeComp_no_cross_edge hT hcu2 hcu3 h23 hx2 hy3 hxy
                · have hyc : y = c := by by_contra hne; rcases hpart_x y hne with h | h | h <;> contradiction
                  subst y
                  simp only [hx1, hx2, hy1, hy2, hy3, ↓reduceDIte]
                  change ((0 : ℕ) = 0 ∧ (e2 ⟨x, hx2⟩).val = 0) ↔ T.Adj x c
                  simp only [true_and, hroot_u u2 hcu2 e2 he2 x hx2]
                  exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
          · by_cases hx3 : x ∈ treeComp hT c u3
            · by_cases hy1 : y ∈ treeComp hT c u1
              · simp only [hx1, hx2, hx3, hy1, ↓reduceDIte, triStar, triStarAdj, Fin.val_mk,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_iff]
                exact fun hxy => treeComp_no_cross_edge hT hcu3 hcu1 h13.symm hx3 hy1 hxy
              · by_cases hy2 : y ∈ treeComp hT c u2
                · simp only [hx1, hx2, hx3, hy1, hy2, ↓reduceDIte, triStar, triStarAdj, Fin.val_mk,
                    Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_iff]
                  exact fun hxy => treeComp_no_cross_edge hT hcu3 hcu2 h23.symm hx3 hy2 hxy
                · by_cases hy3 : y ∈ treeComp hT c u3
                  · simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceDIte]
                    change (((e3 ⟨x, hx3⟩).val + 1) + 1 = (e3 ⟨y, hy3⟩).val + 1 ∨
                      ((e3 ⟨y, hy3⟩).val + 1) + 1 = (e3 ⟨x, hx3⟩).val + 1) ↔ T.Adj x y
                    have hiff := e3.map_rel_iff (a := ⟨x, hx3⟩) (b := ⟨y, hy3⟩)
                    simp only [pathG, SimpleGraph.pathGraph_adj] at hiff
                    constructor
                    · intro h; exact hiff.mp (by omega)
                    · intro h; have := hiff.mpr h; omega
                  · have hyc : y = c := by by_contra hne; rcases hpart_x y hne with h | h | h <;> contradiction
                    subst y
                    simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceDIte]
                    change (((e3 ⟨x, hx3⟩).val + 1) + 1 = 0 ∨ 0 + 1 = (e3 ⟨x, hx3⟩).val + 1) ↔ T.Adj x c
                    have h0iff := hroot_u u3 hcu3 e3 he3 x hx3
                    constructor
                    · intro h; exact (h0iff.mp (by omega)).symm
                    · intro h; right; have := h0iff.mpr h.symm; omega
            · have hxc : x = c := by by_contra hne; rcases hpart_x x hne with h | h | h <;> contradiction
              subst x
              by_cases hy1 : y ∈ treeComp hT c u1
              · simp only [hx1, hx2, hx3, hy1, ↓reduceDIte]
                change ((e1 ⟨y, hy1⟩).val = 0 ∧ (0 : ℕ) = 0) ↔ T.Adj c y
                simp only [and_true]
                exact hroot_u u1 hcu1 e1 he1 y hy1
              · by_cases hy2 : y ∈ treeComp hT c u2
                · simp only [hx1, hx2, hx3, hy1, hy2, ↓reduceDIte]
                  change ((0 : ℕ) = 0 ∧ (e2 ⟨y, hy2⟩).val = 0) ↔ T.Adj c y
                  simp only [true_and]
                  exact hroot_u u2 hcu2 e2 he2 y hy2
                · by_cases hy3 : y ∈ treeComp hT c u3
                  · simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceDIte]
                    change (0 + 1 = (e3 ⟨y, hy3⟩).val + 1 ∨ ((e3 ⟨y, hy3⟩).val + 1) + 1 = 0) ↔ T.Adj c y
                    have h0iff := hroot_u u3 hcu3 e3 he3 y hy3
                    constructor
                    · intro h; exact h0iff.mp (by omega)
                    · intro h; left; have := h0iff.mpr h; omega
                  · have hyc : y = c := by by_contra hne; rcases hpart_x y hne with h | h | h <;> contradiction
                    subst y
                    simp [hx1, hx2, hx3, triStar, triStarAdj] }
  have hcard_eq : a + b + k + 1 = n := by
    have h1 := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin, Fintype.card_sum] at h1
    omega
  exact ⟨a, b, k, ha, hb, hk, hcard_eq, ⟨iso⟩⟩

lemma hom_tree_le_self_of_three_leaves {n : ℕ} (hn : 4 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree)
    (hlv : (Finset.univ.filter fun v : Fin n => T.degree v = 1).card = 3) :
    hom T (pathG n) ≤ hom T T := by
  rcases isTree_three_leaves_iso_triStar hn hT hlv with ⟨a, b, k, ha, hb, hk, hsum, ⟨e⟩⟩
  have h1 : hom T (pathG n) = hom (triStar a b k) (triPath a b k) := by
    subst hsum
    exact hom_congr e (triPath_iso_pathG a b k).symm
  have h2 : hom T T = hom (triStar a b k) (triStar a b k) := hom_congr e e
  rw [h1, h2]
  exact hom_triStar_path_le_self ha hb hk

/-! ### Module E1: Markov Chain Lower Bound and Degree-Markov Product Bound -/

lemma log_sum_ge_weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, 0 < f i) :
    ∑ i ∈ s, w i * Real.log (f i / w i) ≤ Real.log (∑ i ∈ s, f i) := by
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp at hw1
  set S := ∑ i ∈ s, f i
  have hS_pos : 0 < S := Finset.sum_pos hf hs_ne
  have hdiff : (∑ i ∈ s, w i * Real.log (f i / w i)) - Real.log S =
      ∑ i ∈ s, w i * Real.log (f i / (w i * S)) := by
    have h1 : Real.log S = ∑ i ∈ s, w i * Real.log S := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi := hw i hi
    have hfi := hf i hi
    rw [← mul_sub, Real.log_div (ne_of_gt hfi) (ne_of_gt hwi),
      Real.log_div (ne_of_gt hfi) (ne_of_gt (mul_pos hwi hS_pos)),
      Real.log_mul (ne_of_gt hwi) (ne_of_gt hS_pos)]
    ring
  have hle : ∑ i ∈ s, w i * Real.log (f i / (w i * S)) ≤
      ∑ i ∈ s, w i * (f i / (w i * S) - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hwi := hw i hi
    have hfi := hf i hi
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hfi (mul_pos hwi hS_pos))) (le_of_lt hwi)
  have hzero : ∑ i ∈ s, w i * (f i / (w i * S) - 1) = 0 := by
    have hterm : ∀ i ∈ s, w i * (f i / (w i * S) - 1) = f i / S - w i := fun i hi => by
      have hwi : w i ≠ 0 := ne_of_gt (hw i hi)
      have hSn : S ≠ 0 := ne_of_gt hS_pos
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, hw1]
    simp [S, div_self (ne_of_gt hS_pos)]
  linarith

lemma RTree.nonRootLeaves_le_size_sub_one (t : RTree) : t.nonRootLeaves ≤ t.size - 1 := by
  suffices hgen : ∀ k : ℕ, ∀ u : RTree, u.size ≤ k → u.nonRootLeaves ≤ u.size - 1 from
    hgen t.size t le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu
    cases u with
    | node cs =>
      simp only [RTree.nonRootLeaves, RTree.size, Nat.add_sub_cancel_left]
      have hsz_lt : ∀ c ∈ cs, c.size < k := fun c hc => by
        have hmem : c.size ≤ (cs.map RTree.size).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simp only [RTree.size] at hu
        omega
      have hle_c : ∀ c ∈ cs, (if c.isLeaf = true then 1 else c.nonRootLeaves) ≤ c.size := fun c hc => by
        by_cases h : c.isLeaf = true
        · rw [if_pos h]; exact c.size_pos
        · rw [if_neg h]; have := ih c.size (hsz_lt c hc) c le_rfl; have := c.size_pos; omega
      clear ih hsz_lt hu
      induction cs with
      | nil => simp
      | cons c cs' ihc =>
        simp only [List.map_cons, List.sum_cons]
        have hc := hle_c c (List.mem_cons_self ..)
        have hcs := ihc fun x hx => hle_c x (List.mem_cons_of_mem c hx)
        omega

lemma list_sum_sub_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map fun a => g a - f a).sum = (l.map g).sum - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hsum_le : (t.map f).sum ≤ (t.map g).sum := by
      have ht_all : ∀ x ∈ t, f x ≤ g x := fun x hx => h x (List.mem_cons_of_mem a hx)
      clear ih ht ha h a
      induction t with
      | nil => simp
      | cons b t' iht =>
        simp only [List.map_cons, List.sum_cons]
        have hb := ht_all b (List.mem_cons_self ..)
        have ht' := iht (fun x hx => ht_all x (List.mem_cons_of_mem b hx))
        omega
    omega

lemma markov_HPQ_le_HDQ {β : Type*} [Fintype β] {G : SimpleGraph β} [DecidableRel G.Adj]
    (hdeg : ∀ x : β, 0 < G.degree x)
    (p : β → β → ℝ) (hp_pos : ∀ x y, G.Adj x y → 0 < p x y)
    (hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1)
    (q : β → ℝ) (hq_pos : ∀ x, 0 < q x) :
    (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      ∑ x : β, q x * Real.log (G.degree x : ℝ) := by
  refine Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hq_pos x))
  have h1 := log_sum_ge_weighted (G.neighborFinset x) (p x) (fun _ => 1)
    (fun y hy => hp_pos x y ((SimpleGraph.mem_neighborFinset G x y).mp hy))
    (hp_sum x) (fun _ _ => zero_lt_one)
  have hcard : (∑ _y ∈ G.neighborFinset x, (1 : ℝ)) = (G.degree x : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  rwa [hcard] at h1

lemma markov_flog_ge {β : Type*} [Fintype β] {G : SimpleGraph β} [DecidableRel G.Adj]
    (hdeg : ∀ x : β, 0 < G.degree x)
    (p : β → β → ℝ) (hp_pos : ∀ x y, G.Adj x y → 0 < p x y)
    (hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1)
    (q : β → ℝ) (hq_pos : ∀ x, 0 < q x)
    (hq_stat : ∀ y, ∑ x ∈ G.neighborFinset y, q x * p x y = q y) :
    ∀ t : RTree,
      (t.nonRootLeaves : ℝ) * (∑ x : β, q x * Real.log (G.degree x : ℝ)) +
      ((t.size - 1 - t.nonRootLeaves : ℕ) : ℝ) *
        (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      ∑ x : β, q x * Real.log (t.homVec G x : ℝ) := by
  set HDQ := ∑ x : β, q x * Real.log (G.degree x : ℝ)
  set HPQ := ∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)
  suffices hgen : ∀ k : ℕ, ∀ t : RTree, t.size ≤ k →
      (t.nonRootLeaves : ℝ) * HDQ + ((t.size - 1 - t.nonRootLeaves : ℕ) : ℝ) * HPQ ≤
      ∑ x : β, q x * Real.log (t.homVec G x : ℝ) from fun t => hgen t.size t le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht_sz
    cases t with
    | node cs =>
      have hsz_lt : ∀ c ∈ cs, c.size < k := fun c hc => by
        have hmem : c.size ≤ (cs.map RTree.size).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simp only [RTree.size] at ht_sz
        omega
      -- Expand log of product over children cs
      have hlog_prod : ∀ x : β, Real.log ((RTree.node cs).homVec G x : ℝ) =
          (cs.map fun c => Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ))).sum := by
        intro x
        rw [RTree.homVec_node]
        have hcast_prod : (((cs.map fun c => ∑ y ∈ G.neighborFinset x, c.homVec G y).prod : ℕ) : ℝ) =
            (cs.map fun c => ∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)).prod := by
          rw [Nat.cast_list_prod, List.map_map]
          congr 1; refine List.map_congr_left fun c _ => by simp
        rw [hcast_prod]
        have hpos_all : ∀ a ∈ cs.map (fun c => ∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)), a ≠ 0 := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
          have hne : (G.neighborFinset x).Nonempty := by
            rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x
          exact ne_of_gt (Finset.sum_pos (fun y _ => Nat.cast_pos.mpr (RTree.homVec_pos hdeg c y)) hne)
        rw [Real.log_list_prod hpos_all, List.map_map]
        rfl
      have hsum_swap : (∑ x : β, q x * Real.log ((RTree.node cs).homVec G x : ℝ)) =
          (cs.map fun c => ∑ x : β, q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ))).sum := by
        have h1 : ∀ x : β, q x * Real.log ((RTree.node cs).homVec G x : ℝ) =
            (cs.map fun c => q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ))).sum := by
          intro x
          rw [hlog_prod x]
          have hmul_sum : ∀ (c : ℝ) (l : List ℝ), c * l.sum = (l.map (c * ·)).sum := by
            intro c l; induction l with
            | nil => simp
            | cons y l' ihl => simp [mul_add, ihl]
          rw [hmul_sum, List.map_map]
          rfl
        simp_rw [h1]
        clear h1 hlog_prod hsz_lt ht_sz ih
        induction cs with
        | nil => simp
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihc]
      rw [hsum_swap]
      -- Bound each child c in cs
      have hchild : ∀ c ∈ cs,
          ((if c.isLeaf = true then 1 else c.nonRootLeaves : ℕ) : ℝ) * HDQ +
          ((c.size - (if c.isLeaf = true then 1 else c.nonRootLeaves) : ℕ) : ℝ) * HPQ ≤
          ∑ x : β, q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)) := by
        intro c hc_mem
        by_cases hleaf : c.isLeaf = true
        · rw [if_pos hleaf]
          have hc1 : c.size = 1 := (RTree.isLeaf_iff_size_eq_one c).mp hleaf
          have hc_node : c = RTree.node [] := by
            cases c with | node l => cases l with | nil => rfl | cons _ _ => simp [RTree.isLeaf] at hleaf
          subst hc_node
          simp only [hc1, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
            RTree.homVec_leaf, Nat.cast_one]
          refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
        · rw [if_neg hleaf]
          have hc_ge2 : 2 ≤ c.size := by
            have h1 := c.size_pos
            have hne : c.size ≠ 1 := fun h => hleaf ((RTree.isLeaf_iff_size_eq_one c).mpr h)
            omega
          have hlv_le := RTree.nonRootLeaves_le_size_sub_one c
          have hstep : HPQ + (∑ y : β, q y * Real.log (c.homVec G y : ℝ)) ≤
              ∑ x : β, q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)) := by
            have hpt : ∀ x : β,
                (∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) +
                (∑ y ∈ G.neighborFinset x, p x y * Real.log (c.homVec G y : ℝ)) ≤
                Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)) := by
              intro x
              have hw := log_sum_ge_weighted (G.neighborFinset x) (p x) (fun y => (c.homVec G y : ℝ))
                (fun y hy => hp_pos x y ((SimpleGraph.mem_neighborFinset G x y).mp hy))
                (hp_sum x) (fun y _ => Nat.cast_pos.mpr (RTree.homVec_pos hdeg c y))
              have heq : (∑ y ∈ G.neighborFinset x, p x y * Real.log ((c.homVec G y : ℝ) / p x y)) =
                  (∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) +
                  (∑ y ∈ G.neighborFinset x, p x y * Real.log (c.homVec G y : ℝ)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y hy => ?_
                have hpy := hp_pos x y ((SimpleGraph.mem_neighborFinset G x y).mp hy)
                have hcy : 0 < (c.homVec G y : ℝ) := Nat.cast_pos.mpr (RTree.homVec_pos hdeg c y)
                rw [Real.log_div (ne_of_gt hcy) (ne_of_gt hpy),
                  Real.log_div one_ne_zero (ne_of_gt hpy), Real.log_one]
                ring
              linarith
            have hsum_q : HPQ + ∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (c.homVec G y : ℝ) ≤
                ∑ x : β, q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (hpt x) (le_of_lt (hq_pos x))
            have hswap_q : (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (c.homVec G y : ℝ)) =
                ∑ y : β, q y * Real.log (c.homVec G y : ℝ) := by
              classical
              calc ∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (c.homVec G y : ℝ)
                  = ∑ x : β, ∑ y : β, if G.Adj x y then q x * p x y * Real.log (c.homVec G y : ℝ) else 0 := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.mul_sum, ← Finset.sum_filter]
                      have hf : Finset.univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
                        ext y; simp [SimpleGraph.mem_neighborFinset]
                      rw [hf]
                      exact Finset.sum_congr rfl fun y _ => by ring
                _ = ∑ y : β, ∑ x : β, if G.Adj x y then q x * p x y * Real.log (c.homVec G y : ℝ) else 0 :=
                      Finset.sum_comm
                _ = ∑ y : β, (∑ x ∈ G.neighborFinset y, q x * p x y) * Real.log (c.homVec G y : ℝ) := by
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [← Finset.sum_filter]
                      have hf : Finset.univ.filter (fun x => G.Adj x y) = G.neighborFinset y := by
                        ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
                      rw [hf, Finset.sum_mul]
                _ = ∑ y : β, q y * Real.log (c.homVec G y : ℝ) := by
                      refine Finset.sum_congr rfl fun y _ => by rw [hq_stat y]
            linarith
          have hih := ih c.size (hsz_lt c hc_mem) c le_rfl
          have hsub_eq : (c.size - c.nonRootLeaves : ℕ) = 1 + (c.size - 1 - c.nonRootLeaves) := by omega
          rw [hsub_eq]
          push_cast
          linarith
      -- Sum hchild over cs
      have hsum_le : (cs.map fun c =>
          ((if c.isLeaf = true then 1 else c.nonRootLeaves : ℕ) : ℝ) * HDQ +
          ((c.size - (if c.isLeaf = true then 1 else c.nonRootLeaves) : ℕ) : ℝ) * HPQ).sum ≤
          (cs.map fun c => ∑ x : β, q x * Real.log (∑ y ∈ G.neighborFinset x, (c.homVec G y : ℝ))).sum := by
        have hgen : ∀ (l : List RTree) (f g : RTree → ℝ), (∀ c ∈ l, f c ≤ g c) →
            (l.map f).sum ≤ (l.map g).sum := by
          intro l f g hfg
          induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hfg a (List.mem_cons_self ..))
              (iht fun x hx => hfg x (List.mem_cons_of_mem a hx))
        exact hgen cs _ _ hchild
      have hlhs_eq : (cs.map fun c =>
          ((if c.isLeaf = true then 1 else c.nonRootLeaves : ℕ) : ℝ) * HDQ +
          ((c.size - (if c.isLeaf = true then 1 else c.nonRootLeaves) : ℕ) : ℝ) * HPQ).sum =
          ((RTree.node cs).nonRootLeaves : ℝ) * HDQ +
          (((RTree.node cs).size - 1 - (RTree.node cs).nonRootLeaves : ℕ) : ℝ) * HPQ := by
        have hsplit : ∀ (l : List RTree) (f g : RTree → ℝ),
            (l.map fun c => f c + g c).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons a t iht => simp [iht]; ring
        have hmul_r : ∀ (l : List RTree) (f : RTree → ℕ) (C : ℝ),
            (l.map fun c => (f c : ℝ) * C).sum = ((l.map f).sum : ℝ) * C := by
          intro l f C
          induction l with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, iht]
        rw [hsplit, hmul_r, hmul_r]
        have hsub := list_sum_sub_le cs (fun c => if c.isLeaf = true then 1 else c.nonRootLeaves)
          RTree.size (fun c _ => by
            by_cases h : c.isLeaf = true
            · rw [if_pos h]; exact c.size_pos
            · rw [if_neg h]; have := RTree.nonRootLeaves_le_size_sub_one c; have := c.size_pos; omega)
        rw [hsub]
        simp [RTree.nonRootLeaves, RTree.size]
      linarith

lemma hom_ge_exp_markov_base {m : ℕ} (hm : 2 ≤ m) {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH : H.IsTree) {β : Type} [Fintype β] {G : SimpleGraph β} [DecidableRel G.Adj]
    (hdeg : ∀ x : β, 0 < G.degree x)
    (p : β → β → ℝ) (hp_pos : ∀ x y, G.Adj x y → 0 < p x y)
    (hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1)
    (q : β → ℝ) (hq_pos : ∀ x, 0 < q x) (hq_sum : ∑ x : β, q x = 1)
    (hq_stat : ∀ y, ∑ x ∈ G.neighborFinset y, q x * p x y = q y) :
    (∑ x : β, q x * Real.log (1 / q x)) +
      ((m - 1 : ℕ) : ℝ) * (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      Real.log (hom H G : ℝ) := by
  classical
  let r0 : Fin m := ⟨0, by omega⟩
  rcases exists_rtree_of_isTree m H hH (Fintype.card_fin m) r0 with ⟨t, ht_sz, _, ht_hv⟩
  simp only [Fintype.card_fin] at ht_sz
  have hhom_eq : (hom H G : ℝ) = ∑ x : β, (t.homVec G x : ℝ) := by
    rw [hom_eq_sum_homRoot H r0 G]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [ht_hv G x]
  rw [hhom_eq]
  have htop := log_sum_ge_weighted Finset.univ q (fun x => (t.homVec G x : ℝ))
    (fun x _ => hq_pos x) hq_sum (fun x _ => Nat.cast_pos.mpr (RTree.homVec_pos hdeg t x))
  have hsplit : (∑ x : β, q x * Real.log ((t.homVec G x : ℝ) / q x)) =
      (∑ x : β, q x * Real.log (1 / q x)) + (∑ x : β, q x * Real.log (t.homVec G x : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hqx := hq_pos x
    have htx : 0 < (t.homVec G x : ℝ) := Nat.cast_pos.mpr (RTree.homVec_pos hdeg t x)
    rw [Real.log_div (ne_of_gt htx) (ne_of_gt hqx),
      Real.log_div one_ne_zero (ne_of_gt hqx), Real.log_one]
    ring
  have hflog := markov_flog_ge hdeg p hp_pos hp_sum q hq_pos hq_stat t
  have hle_ent := markov_HPQ_le_HDQ hdeg p hp_pos hp_sum q hq_pos
  have hlv_le := RTree.nonRootLeaves_le_size_sub_one t
  have hmul_le : (t.nonRootLeaves : ℝ) * (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      (t.nonRootLeaves : ℝ) * (∑ x : β, q x * Real.log (G.degree x : ℝ)) :=
    mul_le_mul_of_nonneg_left hle_ent (Nat.cast_nonneg _)
  have hcast : ((t.nonRootLeaves : ℝ) + ((t.size - 1 - t.nonRootLeaves : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
    have : t.nonRootLeaves + (t.size - 1 - t.nonRootLeaves) = m - 1 := by omega
    exact_mod_cast this
  rw [← hcast, add_mul]
  linarith

lemma hom_ge_exp_markov_two {m : ℕ} (hm : 3 ≤ m) {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH : H.IsTree) {β : Type} [Fintype β] {G : SimpleGraph β} [DecidableRel G.Adj]
    (hdeg : ∀ x : β, 0 < G.degree x)
    (p : β → β → ℝ) (hp_pos : ∀ x y, G.Adj x y → 0 < p x y)
    (hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1)
    (q : β → ℝ) (hq_pos : ∀ x, 0 < q x) (hq_sum : ∑ x : β, q x = 1)
    (hq_stat : ∀ y, ∑ x ∈ G.neighborFinset y, q x * p x y = q y) :
    (∑ x : β, q x * Real.log (1 / q x)) +
      2 * (∑ x : β, q x * Real.log (G.degree x : ℝ)) +
      ((m - 3 : ℕ) : ℝ) * (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      Real.log (hom H G : ℝ) := by
  classical
  -- A tree on m ≥ 3 vertices has a non-leaf vertex r0 (degree ≥ 2) and ≥ 2 leaves
  have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hedge := hH.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  have hdeg_pos : ∀ v : Fin m, 1 ≤ H.degree v := by
    intro v
    have hne : ∃ w : Fin m, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    rcases hne with ⟨w, hw⟩
    cases hp : treePath hH v w with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hvu⟩
  have hex_nonleaf : ∃ r0 : Fin m, 2 ≤ H.degree r0 := by
    by_contra h
    push Not at h
    have hle : ∑ v : Fin m, H.degree v ≤ ∑ _v : Fin m, 1 :=
      Finset.sum_le_sum fun v _ => by have := h v; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  rcases hex_nonleaf with ⟨r0, hr0⟩
  -- Every tree on m ≥ 3 vertices has at least 2 leaves
  have htwo_leaves : 2 ≤ (Finset.univ.filter fun w : Fin m => w ≠ r0 ∧ H.degree w = 1).card := by
    have hfilt_eq : (Finset.univ.filter fun w : Fin m => w ≠ r0 ∧ H.degree w = 1) =
        (Finset.univ.filter fun w : Fin m => H.degree w = 1) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; omega, h⟩⟩
    rw [hfilt_eq]
    let L := Finset.univ.filter fun w : Fin m => H.degree w = 1
    let R := Finset.univ.filter fun w : Fin m => 2 ≤ H.degree w
    have hpart : ∑ v : Fin m, H.degree v = (∑ v ∈ L, H.degree v) + ∑ v ∈ R, H.degree v := by
      rw [← Finset.sum_union]
      · congr 1; ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        have := hdeg_pos v; omega
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [L, R, Finset.mem_filter] at h1 h2; omega
    have hL : ∑ v ∈ L, H.degree v = L.card := by
      rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul, mul_one]
    have hR : 2 * R.card ≤ ∑ v ∈ R, H.degree v := by
      calc 2 * R.card = ∑ _v ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ R, H.degree v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have hcard_sum : L.card + R.card = m := by
      have : L ∪ R = Finset.univ := by
        ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hdeg_pos v; omega
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro v h1 h2; simp only [L, R, Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj, this, Finset.card_univ, Fintype.card_fin]
    change 2 ≤ L.card
    omega
  rcases exists_rtree_of_isTree m H hH (Fintype.card_fin m) r0 with ⟨t, ht_sz, ht_lv, ht_hv⟩
  simp only [Fintype.card_fin] at ht_sz
  have hhom_eq : (hom H G : ℝ) = ∑ x : β, (t.homVec G x : ℝ) := by
    rw [hom_eq_sum_homRoot H r0 G]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [ht_hv G x]
  rw [hhom_eq]
  have htop := log_sum_ge_weighted Finset.univ q (fun x => (t.homVec G x : ℝ))
    (fun x _ => hq_pos x) hq_sum (fun x _ => Nat.cast_pos.mpr (RTree.homVec_pos hdeg t x))
  have hsplit : (∑ x : β, q x * Real.log ((t.homVec G x : ℝ) / q x)) =
      (∑ x : β, q x * Real.log (1 / q x)) + (∑ x : β, q x * Real.log (t.homVec G x : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hqx := hq_pos x
    have htx : 0 < (t.homVec G x : ℝ) := Nat.cast_pos.mpr (RTree.homVec_pos hdeg t x)
    rw [Real.log_div (ne_of_gt htx) (ne_of_gt hqx),
      Real.log_div one_ne_zero (ne_of_gt hqx), Real.log_one]
    ring
  have hflog := markov_flog_ge hdeg p hp_pos hp_sum q hq_pos hq_stat t
  have hle_ent := markov_HPQ_le_HDQ hdeg p hp_pos hp_sum q hq_pos
  have hlv_le := RTree.nonRootLeaves_le_size_sub_one t
  have hlv_ge2 : 2 ≤ t.nonRootLeaves := by omega
  have hdiff_nn : (0 : ℝ) ≤ ((t.nonRootLeaves - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul_le : ((t.nonRootLeaves - 2 : ℕ) : ℝ) *
        (∑ x : β, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) ≤
      ((t.nonRootLeaves - 2 : ℕ) : ℝ) * (∑ x : β, q x * Real.log (G.degree x : ℝ)) :=
    mul_le_mul_of_nonneg_left hle_ent hdiff_nn
  have hcast1 : (t.nonRootLeaves : ℝ) = 2 + ((t.nonRootLeaves - 2 : ℕ) : ℝ) := by
    have : t.nonRootLeaves = 2 + (t.nonRootLeaves - 2) := by omega
    exact_mod_cast this
  have hcast2 : ((t.nonRootLeaves - 2 : ℕ) : ℝ) + ((t.size - 1 - t.nonRootLeaves : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) := by
    have : (t.nonRootLeaves - 2) + (t.size - 1 - t.nonRootLeaves) = m - 3 := by omega
    exact_mod_cast this
  rw [hcast1, add_mul] at hflog
  rw [← hcast2, add_mul]
  linarith

-- Theorem degree-markov + Pure-Nat product bound for all trees with deg ≥ 4 or ≥ 3 deg-3 vertices
lemma hom_ge_of_prod_deg_pow_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.IsTree)
    (hprod : 2 ^ (2 * (n - 1)) ≤ ∏ x : Fin n, (G.degree x) ^ (G.degree x)) :
    (n - 2) * 2 ^ (m - 1) + 2 ≤ hom H G := by
  classical
  have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hedge := hG.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  have hdeg_sum : ∑ x : Fin n, G.degree x = 2 * (n - 1) := by omega
  have hdeg_pos : ∀ x : Fin n, 0 < G.degree x := by
    intro v
    have hne : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    rcases hne with ⟨w, hw⟩
    cases hp : treePath hG v w with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu⟩
  set E : ℝ := ((2 * (n - 1) : ℕ) : ℝ)
  have hE_pos : 0 < E := by dsimp only [E]; exact_mod_cast (show 0 < 2 * (n - 1) by omega)
  let p : Fin n → Fin n → ℝ := fun x _ => 1 / (G.degree x : ℝ)
  let q : Fin n → ℝ := fun x => (G.degree x : ℝ) / E
  have hp_pos : ∀ x y, G.Adj x y → 0 < p x y := fun x _ _ =>
    div_pos one_pos (Nat.cast_pos.mpr (hdeg_pos x))
  have hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1 := fun x => by
    simp only [p, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hd : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg_pos x))
    field_simp
  have hq_pos : ∀ x, 0 < q x := fun x => div_pos (Nat.cast_pos.mpr (hdeg_pos x)) hE_pos
  have hq_sum : ∑ x : Fin n, q x = 1 := by
    simp only [q, ← Finset.sum_div]
    have hs : (∑ x : Fin n, (G.degree x : ℝ)) = E := by dsimp only [E]; exact_mod_cast hdeg_sum
    rw [hs, div_self (ne_of_gt hE_pos)]
  have hq_stat : ∀ y, ∑ x ∈ G.neighborFinset y, q x * p x y = q y := fun y => by
    have hterm : ∀ x ∈ G.neighborFinset y, q x * p x y = 1 / E := fun x _ => by
      simp only [q, p]
      have hd : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg_pos x))
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp only [q]; ring
  have hbase := hom_ge_exp_markov_base hm hH hdeg_pos p hp_pos hp_sum q hq_pos hq_sum hq_stat
  -- Compute H_PQ = (1 / E) * log (∏ d_x^{d_x}) ≥ log 2, and H_Q + H_PQ = log E
  have hHPQ_eq : (∑ x : Fin n, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) =
      (1 / E) * Real.log ((∏ x : Fin n, (G.degree x) ^ (G.degree x) : ℕ) : ℝ) := by
    have hinner : ∀ x : Fin n, (∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) =
        Real.log (G.degree x : ℝ) := fun x => by
      have h1 : ∀ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y) =
          (1 / (G.degree x : ℝ)) * Real.log (G.degree x : ℝ) := fun _ _ => by
        simp only [p, one_div_one_div]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hd : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg_pos x))
      field_simp
    simp_rw [hinner]
    have hprod_log : Real.log ((∏ x : Fin n, (G.degree x) ^ (G.degree x) : ℕ) : ℝ) =
        ∑ x : Fin n, (G.degree x : ℝ) * Real.log (G.degree x : ℝ) := by
      push_cast
      rw [Real.log_prod (fun x _ => pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr (hdeg_pos x))))]
      exact Finset.sum_congr rfl fun x _ => Real.log_pow (G.degree x : ℝ) (G.degree x)
    rw [hprod_log, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by simp only [q]; ring
  have hHPQ_ge : Real.log 2 ≤
      (∑ x : Fin n, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) := by
    rw [hHPQ_eq]
    have hprod_R : ((2 ^ (2 * (n - 1)) : ℕ) : ℝ) ≤ ((∏ x : Fin n, (G.degree x) ^ (G.degree x) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hprod
    have hlog_le : Real.log ((2 ^ (2 * (n - 1)) : ℕ) : ℝ) ≤
        Real.log ((∏ x : Fin n, (G.degree x) ^ (G.degree x) : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hprod_R
    have hlog2 : Real.log ((2 ^ (2 * (n - 1)) : ℕ) : ℝ) = E * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]; simp [E]
    rw [hlog2] at hlog_le
    have hE_ne : E ≠ 0 := ne_of_gt hE_pos
    calc Real.log 2 = (1 / E) * (E * Real.log 2) := by field_simp
      _ ≤ (1 / E) * Real.log ((∏ x : Fin n, (G.degree x) ^ (G.degree x) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hHQ_plus_HPQ : (∑ x : Fin n, q x * Real.log (1 / q x)) +
      (∑ x : Fin n, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) = Real.log E := by
    have hinner : ∀ x : Fin n, (∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) =
        Real.log (G.degree x : ℝ) := fun x => by
      have h1 : ∀ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y) =
          (1 / (G.degree x : ℝ)) * Real.log (G.degree x : ℝ) := fun _ _ => by
        simp only [p, one_div_one_div]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hd : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg_pos x))
      field_simp
    simp_rw [hinner]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x : Fin n, q x * Real.log (1 / q x) + q x * Real.log (G.degree x : ℝ) =
        q x * Real.log E := fun x => by
      have hd : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
      have h1q : 1 / q x = E / (G.degree x : ℝ) := by
        have hE_ne : E ≠ 0 := ne_of_gt hE_pos
        have hd_ne : (G.degree x : ℝ) ≠ 0 := ne_of_gt hd
        simp only [q]; field_simp
      rw [h1q, Real.log_div (ne_of_gt hE_pos) (ne_of_gt hd)]
      ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_mul, hq_sum, one_mul]
  have hm_split : ((m - 1 : ℕ) : ℝ) = 1 + ((m - 2 : ℕ) : ℝ) := by
    have : m - 1 = 1 + (m - 2) := by omega
    exact_mod_cast this
  have hlog_fin : Real.log (((n - 1) * 2 ^ (m - 1) : ℕ) : ℝ) ≤ Real.log (hom H G : ℝ) := by
    have hlog_lhs : Real.log (((n - 1) * 2 ^ (m - 1) : ℕ) : ℝ) =
        Real.log E + ((m - 2 : ℕ) : ℝ) * Real.log 2 := by
      have hnat : ((n - 1) * 2 ^ (m - 1) : ℕ) = (2 * (n - 1)) * 2 ^ (m - 2) := by
        have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
        rw [hpow]; ring
      rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      change Real.log (E * (2 : ℝ) ^ (m - 2)) = Real.log E + ((m - 2 : ℕ) : ℝ) * Real.log 2
      rw [Real.log_mul (ne_of_gt hE_pos) (by positivity), Real.log_pow]
    rw [hlog_lhs]
    have hmul := mul_le_mul_of_nonneg_left hHPQ_ge (Nat.cast_nonneg (m - 2))
    rw [hm_split] at hbase
    linarith
  have hhom_pos : 0 < (hom H G : ℝ) := by
    have : 0 < hom H G := by
      rw [hom_eq_sum_homRoot H ⟨0, by omega⟩ G]
      rcases exists_rtree_of_isTree m H hH (Fintype.card_fin m) ⟨0, by omega⟩ with ⟨t, _, _, ht_hv⟩
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
      rw [← ht_hv G x]; exact RTree.homVec_pos hdeg_pos t x
    exact_mod_cast this
  have hreal_le : (((n - 1) * 2 ^ (m - 1) : ℕ) : ℝ) ≤ (hom H G : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hlog_fin
    have hpos_lhs : (0 : ℝ) < (((n - 1) * 2 ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by omega : 0 < 2))
    rwa [Real.exp_log hpos_lhs, Real.exp_log hhom_pos] at hexp
  have hnat_le : (n - 1) * 2 ^ (m - 1) ≤ hom H G := by exact_mod_cast hreal_le
  have h2m : 2 ≤ 2 ^ (m - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hstep : (n - 2) * 2 ^ (m - 1) + 2 ≤ (n - 1) * 2 ^ (m - 1) := by
    have : (n - 1) * 2 ^ (m - 1) = (n - 2) * 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, add_mul, one_mul]
    omega
  omega

lemma nat_pow_self_ge_two_pow {d : ℕ} (hd : 1 ≤ d) : 2 ^ (2 * d - 2) ≤ d ^ d := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | hd4
  · decide
  · decide
  · decide
  · calc 2 ^ (2 * d - 2) ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4 ^ d := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ d ^ d := Nat.pow_le_pow_left hd4 d

lemma prod_deg_pow_deg_ge_of_deg4_or_three_deg3 {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.IsTree)
    (hcond : (∃ v : Fin n, 4 ≤ G.degree v) ∨ 3 ≤ (Finset.univ.filter fun v : Fin n => G.degree v = 3).card) :
    2 ^ (2 * (n - 1)) ≤ ∏ x : Fin n, (G.degree x) ^ (G.degree x) := by
  classical
  have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hedge := hG.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  have hdeg_pos : ∀ x : Fin n, 1 ≤ G.degree x := by
    intro v
    have hne : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    rcases hne with ⟨w, hw⟩
    cases hp : treePath hG v w with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu⟩
  have hsum_exp : ∑ x : Fin n, (2 * G.degree x - 2) = 2 * (n - 1) - 2 := by
    have h2 : ∑ x : Fin n, ((2 * G.degree x - 2) + 2) = ∑ x : Fin n, (2 * G.degree x) :=
      Finset.sum_congr rfl fun x _ => by have := hdeg_pos x; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum] at h2
    omega
  have hpow_total : 4 * ∏ x : Fin n, 2 ^ (2 * G.degree x - 2) = 2 ^ (2 * (n - 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum_exp]
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_add]
    congr 1; omega
  rw [← hpow_total]
  rcases hcond with ⟨v0, hv0⟩ | h3
  · rw [← Finset.mul_prod_erase Finset.univ (fun x => (G.degree x) ^ (G.degree x)) (Finset.mem_univ v0),
      ← Finset.mul_prod_erase Finset.univ (fun x => 2 ^ (2 * G.degree x - 2)) (Finset.mem_univ v0),
      ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun x _ => nat_pow_self_ge_two_pow (hdeg_pos x))
    calc 4 * 2 ^ (2 * G.degree v0 - 2) = 2 ^ 2 * 2 ^ (2 * G.degree v0 - 2) := by norm_num
      _ = 2 ^ (2 * G.degree v0) := by rw [← pow_add]; congr 1; omega
      _ = 4 ^ (G.degree v0) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ (G.degree v0) ^ (G.degree v0) := Nat.pow_le_pow_left hv0 _
  · rcases Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.filter fun v : Fin n => G.degree v = 3).card) with
      ⟨v1, hv1, v2, hv2, v3, hv3, h12, h13, h23⟩
    have hd1 : G.degree v1 = 3 := (Finset.mem_filter.mp hv1).2
    have hd2 : G.degree v2 = 3 := (Finset.mem_filter.mp hv2).2
    have hd3 : G.degree v3 = 3 := (Finset.mem_filter.mp hv3).2
    let S3 : Finset (Fin n) := {v1, v2, v3}
    have hS3_sub : S3 ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_mul_prod_compl S3 (fun x => (G.degree x) ^ (G.degree x)),
      ← Finset.prod_mul_prod_compl S3 (fun x => 2 ^ (2 * G.degree x - 2)),
      ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun x _ => nat_pow_self_ge_two_pow (hdeg_pos x))
    have hv1_not : v1 ∉ ({v2, v3} : Finset (Fin n)) := by simp [h12, h13]
    have hv2_not : v2 ∉ ({v3} : Finset (Fin n)) := by simp [h23]
    simp only [S3, Finset.prod_insert hv1_not, Finset.prod_insert hv2_not, Finset.prod_singleton,
      hd1, hd2, hd3]
    norm_num

/-! ### Module E2 & E3: Double-Star 4-Leaf Trees (`DS4`) and LS-Switch -/

inductive DS4 (a b c d e : ℕ) where
  | mid : Fin (a + 1) → DS4 a b c d e
  | legB : Fin b → DS4 a b c d e
  | legC : Fin c → DS4 a b c d e
  | legD : Fin d → DS4 a b c d e
  | legE : Fin e → DS4 a b c d e
  deriving DecidableEq

def ds4EquivSum (a b c d e : ℕ) :
    DS4 a b c d e ≃ Fin (a + 1) ⊕ Fin b ⊕ Fin c ⊕ Fin d ⊕ Fin e where
  toFun
    | .mid p => .inl p
    | .legB i => .inr (.inl i)
    | .legC i => .inr (.inr (.inl i))
    | .legD i => .inr (.inr (.inr (.inl i)))
    | .legE i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl p => .mid p
    | .inr (.inl i) => .legB i
    | .inr (.inr (.inl i)) => .legC i
    | .inr (.inr (.inr (.inl i))) => .legD i
    | .inr (.inr (.inr (.inr i))) => .legE i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with p | i | i | i | i <;> rfl

instance ds4Fintype (a b c d e : ℕ) : Fintype (DS4 a b c d e) :=
  Fintype.ofEquiv _ (ds4EquivSum a b c d e).symm

lemma card_ds4 (a b c d e : ℕ) :
    Fintype.card (DS4 a b c d e) = a + 1 + b + c + d + e := by
  rw [Fintype.card_congr (ds4EquivSum a b c d e)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

def ds4Adj (a b c d e : ℕ) : DS4 a b c d e → DS4 a b c d e → Prop
  | .mid p, .mid q => p.val + 1 = q.val ∨ q.val + 1 = p.val
  | .mid p, .legB i => p.val = 0 ∧ i.val = 0
  | .legB i, .mid p => p.val = 0 ∧ i.val = 0
  | .mid p, .legC i => p.val = 0 ∧ i.val = 0
  | .legC i, .mid p => p.val = 0 ∧ i.val = 0
  | .mid p, .legD i => p.val = a ∧ i.val = 0
  | .legD i, .mid p => p.val = a ∧ i.val = 0
  | .mid p, .legE i => p.val = a ∧ i.val = 0
  | .legE i, .mid p => p.val = a ∧ i.val = 0
  | .legB i, .legB j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legC i, .legC j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legD i, .legD j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legE i, .legE j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def doubleStar4 (a b c d e : ℕ) : SimpleGraph (DS4 a b c d e) where
  Adj := ds4Adj a b c d e
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [ds4Adj, or_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp [ds4Adj]⟩

instance ds4DecidableRel (a b c d e : ℕ) : DecidableRel (doubleStar4 a b c d e).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [doubleStar4, ds4Adj] <;> infer_instance

def ds4SwapFun {a b c d e : ℕ} : DS4 a b c d e → DS4 a c b d e
  | .mid p => .mid p
  | .legB i => .legC i
  | .legC i => .legB i
  | .legD i => .legD i
  | .legE i => .legE i

def ds4_swap_bc (a b c d e : ℕ) : doubleStar4 a b c d e ≃g doubleStar4 a c b d e :=
  let eqv : DS4 a b c d e ≃ DS4 a c b d e :=
    { toFun := ds4SwapFun
      invFun := ds4SwapFun
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  { toEquiv := eqv
    map_rel_iff' := by
      intro x y; dsimp only [eqv, Equiv.coe_fn_mk]
      cases x <;> cases y <;> simp [ds4SwapFun, doubleStar4, ds4Adj] }

def ds4FlipFun {a b c d e : ℕ} : DS4 a b c d e → DS4 a d e b c
  | .mid p => .mid ⟨a - p.val, by omega⟩
  | .legB i => .legD i
  | .legC i => .legE i
  | .legD i => .legB i
  | .legE i => .legC i

def ds4_flip (a b c d e : ℕ) : doubleStar4 a b c d e ≃g doubleStar4 a d e b c :=
  let eqv : DS4 a b c d e ≃ DS4 a d e b c :=
    { toFun := ds4FlipFun
      invFun := ds4FlipFun
      left_inv := fun x => by
        cases x with
        | mid p => simp only [ds4FlipFun]; congr 1; apply Fin.ext; dsimp only; omega
        | _ => rfl
      right_inv := fun x => by
        cases x with
        | mid p => simp only [ds4FlipFun]; congr 1; apply Fin.ext; dsimp only; omega
        | _ => rfl }
  { toEquiv := eqv
    map_rel_iff' := by
      intro x y; dsimp only [eqv, Equiv.coe_fn_mk]
      cases x with
      | mid p =>
        have hp := p.isLt
        cases y with
        | mid q => have hq := q.isLt; simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; omega
        | legB i => simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legC i => simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legD i => simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legE i => simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      | legB i =>
        cases y with
        | mid q => have hq := q.isLt; simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legC j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legD j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legE j => simp [ds4FlipFun, doubleStar4, ds4Adj]
      | legC i =>
        cases y with
        | mid q => have hq := q.isLt; simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legC j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legD j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legE j => simp [ds4FlipFun, doubleStar4, ds4Adj]
      | legD i =>
        cases y with
        | mid q => have hq := q.isLt; simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legC j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legD j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legE j => simp [ds4FlipFun, doubleStar4, ds4Adj]
      | legE i =>
        cases y with
        | mid q => have hq := q.isLt; simp only [ds4FlipFun, doubleStar4, ds4Adj, Fin.val_mk]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legC j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legD j => simp [ds4FlipFun, doubleStar4, ds4Adj]
        | legE j => simp [ds4FlipFun, doubleStar4, ds4Adj] }

-- Switched doubleStar4: identical vertex set DS4 (a + 2*k) r c d e,
-- with legC 0 moved from mid 0 to mid (2*k)
def ds4SwitchedAdj (a k r c d e : ℕ) : DS4 (a + 2 * k) r c d e → DS4 (a + 2 * k) r c d e → Prop
  | .mid p, .mid q => p.val + 1 = q.val ∨ q.val + 1 = p.val
  | .mid p, .legB i => p.val = 0 ∧ i.val = 0
  | .legB i, .mid p => p.val = 0 ∧ i.val = 0
  | .mid p, .legC i => p.val = 2 * k ∧ i.val = 0
  | .legC i, .mid p => p.val = 2 * k ∧ i.val = 0
  | .mid p, .legD i => p.val = a + 2 * k ∧ i.val = 0
  | .legD i, .mid p => p.val = a + 2 * k ∧ i.val = 0
  | .mid p, .legE i => p.val = a + 2 * k ∧ i.val = 0
  | .legE i, .mid p => p.val = a + 2 * k ∧ i.val = 0
  | .legB i, .legB j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legC i, .legC j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legD i, .legD j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .legE i, .legE j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def ds4Switched (a k r c d e : ℕ) : SimpleGraph (DS4 (a + 2 * k) r c d e) where
  Adj := ds4SwitchedAdj a k r c d e
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [ds4SwitchedAdj, or_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp [ds4SwitchedAdj]⟩

instance ds4SwitchedDecidableRel (a k r c d e : ℕ) :
    DecidableRel (ds4Switched a k r c d e).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [ds4Switched, ds4SwitchedAdj] <;> infer_instance

def ds4Switched_iso {a k r c d e : ℕ} (hk : 1 ≤ k) :
    ds4Switched a k r c d e ≃g doubleStar4 a (2 * k + r) c d e :=
  let e_equiv : DS4 (a + 2 * k) r c d e ≃ DS4 a (2 * k + r) c d e :=
    { toFun := fun
        | .mid p =>
            if h : p.val < 2 * k then .legB ⟨2 * k - 1 - p.val, by omega⟩
            else .mid ⟨p.val - 2 * k, by omega⟩
        | .legB j => .legB ⟨2 * k + j.val, by omega⟩
        | .legC i => .legC i
        | .legD i => .legD i
        | .legE i => .legE i
      invFun := fun
        | .mid u => .mid ⟨2 * k + u.val, by omega⟩
        | .legB j =>
            if h : j.val < 2 * k then .mid ⟨2 * k - 1 - j.val, by omega⟩
            else .legB ⟨j.val - 2 * k, by omega⟩
        | .legC i => .legC i
        | .legD i => .legD i
        | .legE i => .legE i
      left_inv := fun x => by
        cases x with
        | mid p =>
          by_cases h : p.val < 2 * k
          · simp only [h, ↓reduceDIte, show 2 * k - 1 - p.val < 2 * k by omega]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        | legB j =>
          simp only [show ¬ 2 * k + j.val < 2 * k by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | legC _ => rfl
        | legD _ => rfl
        | legE _ => rfl
      right_inv := fun y => by
        cases y with
        | mid u =>
          simp only [show ¬ 2 * k + u.val < 2 * k by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | legB j =>
          by_cases h : j.val < 2 * k
          · simp only [h, ↓reduceDIte, show 2 * k - 1 - j.val < 2 * k by omega]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        | legC _ => rfl
        | legD _ => rfl
        | legE _ => rfl }
  { toEquiv := e_equiv
    map_rel_iff' := by
      intro x y
      dsimp only [e_equiv, Equiv.coe_fn_mk]
      cases x with
      | mid p =>
        have hp := p.isLt
        by_cases hpx : p.val < 2 * k
        · cases y with
          | mid q =>
            have hq := q.isLt
            by_cases hqy : q.val < 2 * k
            · simp only [hpx, hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
              omega
            · simp only [hpx, hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
              constructor
              · rintro ⟨h1, h2⟩; left; omega
              · rintro (h | h) <;> exact ⟨by omega, by omega⟩
          | legB j =>
            have hj := j.isLt
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · rintro (h | h) <;> exact ⟨by omega, by omega⟩
            · rintro ⟨h1, h2⟩; left; omega
          | legC i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
          | legD i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
          | legE i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
        · cases y with
          | mid q =>
            have hq := q.isLt
            by_cases hqy : q.val < 2 * k
            · simp only [hpx, hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
              constructor
              · rintro ⟨h1, h2⟩; right; omega
              · rintro (h | h) <;> exact ⟨by omega, by omega⟩
            · simp only [hpx, hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
              omega
          | legB j =>
            have hj := j.isLt
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> omega
          | legC i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
          | legD i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
          | legE i =>
            simp only [hpx, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      | legB i =>
        have hi := i.isLt
        cases y with
        | mid q =>
          have hq := q.isLt
          by_cases hqy : q.val < 2 * k
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · rintro (h | h) <;> exact ⟨by omega, by omega⟩
            · rintro ⟨h1, h2⟩; right; omega
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> omega
        | legB j =>
          have hj := j.isLt
          simp only [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
          omega
        | legC _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legD _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legE _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
      | legC i =>
        cases y with
        | mid q =>
          have hq := q.isLt
          by_cases hqy : q.val < 2 * k
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legC _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legD _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legE _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
      | legD i =>
        cases y with
        | mid q =>
          have hq := q.isLt
          by_cases hqy : q.val < 2 * k
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legC _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legD _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legE _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
      | legE i =>
        cases y with
        | mid q =>
          have hq := q.isLt
          by_cases hqy : q.val < 2 * k
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨h1, _⟩; omega
          · simp only [hqy, ↓reduceDIte, doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        | legB _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legC _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legD _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        | legE _ => simp [doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk] }

def ds4LSInv {a k r c d e : ℕ}
    (phi : Fin r → DS4 (a + 2 * k) r c d e)
    (f g : DS4 (a + 2 * k) r c d e → ℕ) : Prop :=
  (∀ s : Fin (k + 1),
    f (.mid ⟨2 * k - s.val, by omega⟩) + f (.mid ⟨s.val, by omega⟩) ≤
      g (.mid ⟨2 * k - s.val, by omega⟩) + g (.mid ⟨s.val, by omega⟩) ∧
    f (.mid ⟨2 * k - s.val, by omega⟩) ≤ g (.mid ⟨2 * k - s.val, by omega⟩) ∧
    f (.mid ⟨s.val, by omega⟩) ≤ g (.mid ⟨2 * k - s.val, by omega⟩)) ∧
  (∀ j : Fin r,
    f (phi j) + f (.legB j) ≤ g (phi j) + g (.legB j) ∧
    f (phi j) ≤ g (phi j) ∧
    f (.legB j) ≤ g (phi j)) ∧
  (∀ v : DS4 (a + 2 * k) r c d e,
    (∀ s : Fin (k + 1), v ≠ .mid ⟨s.val, by omega⟩) →
    (∀ j : Fin r, v ≠ .legB j) →
    f v ≤ g v)

-- LS-switch inequality: hom H (doubleStar4 (a + 2*k) r c d e) ≤ hom H (doubleStar4 a (2*k + r) c d e)
-- for r ∈ {1, 2} and a, k, c, d, e ≥ 1
lemma rtree_ls_switch_ds4 {a k r c d e : ℕ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (t : RTree) :
    t.hom (doubleStar4 (a + 2 * k) r c d e) ≤ t.hom (ds4Switched a k r c d e) := by
  let V := DS4 (a + 2 * k) r c d e
  let G := doubleStar4 (a + 2 * k) r c d e
  let G' := ds4Switched a k r c d e
  let phi : Fin r → V := fun j =>
    if j.val = 0 then .mid ⟨2 * k + 1, by omega⟩
    else if h2 : 2 ≤ a then .mid ⟨2 * k + 2, by omega⟩
    else .legD ⟨0, hd⟩
  let Inv := ds4LSInv phi
  -- Helper: Inv implies f v ≤ g v for all v outside {mid 0..k-1} ∪ {legB _}
  have hInv_ge : ∀ {f g}, Inv f g → ∀ v : V,
      (∀ s : Fin k, v ≠ .mid ⟨s.val, by omega⟩) →
      (∀ j : Fin r, v ≠ .legB j) → f v ≤ g v := by
    intro f g hI v hv1 hv2
    by_cases hvk : v = .mid ⟨k, by omega⟩
    · subst hvk
      have hk_in := hI.1 ⟨k, Nat.lt_succ_self k⟩
      have hmk : (⟨2 * k - k, by omega⟩ : Fin (a + 2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hmk] at hk_in
      exact hk_in.2.1
    · refine hI.2.2 v (fun s hvs => ?_) hv2
      by_cases hsk : s.val < k
      · exact hv1 ⟨s.val, hsk⟩ hvs
      · have hs_eq : s.val = k := by have := s.isLt; omega
        exact hvk (hvs.trans (by congr 1; apply Fin.ext; dsimp; omega))
  -- Helper: Inv is preserved by pointwise multiplication
  have hInv_mul : ∀ (f1 g1 f2 g2 : V → ℕ), Inv f1 g1 → Inv f2 g2 →
      Inv (fun v => f1 v * f2 v) (fun v => g1 v * g2 v) := by
    intro f1 g1 f2 g2 h1 h2
    refine ⟨fun s => ?_, fun j => ?_, fun v hv1 hv2 => Nat.mul_le_mul (h1.2.2 v hv1 hv2) (h2.2.2 v hv1 hv2)⟩
    · have a1 := h1.1 s; have a2 := h2.1 s
      have hf := funny_mul _ _ _ _ _ _ _ _ a1.2.1 a1.2.2 a2.2.1 a2.2.2 a1.1 a2.1
      exact ⟨hf.2.2, hf.1, hf.2.1⟩
    · have a1 := h1.2.1 j; have a2 := h2.2.1 j
      have hf := funny_mul _ _ _ _ _ _ _ _ a1.2.1 a1.2.2 a2.2.1 a2.2.2 a1.1 a2.1
      exact ⟨hf.2.2, hf.1, hf.2.1⟩
  -- Helper: explicit neighborFinset evaluations on G and G'
  have hN_eq : ∀ v : V, v ≠ .mid ⟨0, by omega⟩ → v ≠ .mid ⟨2 * k, by omega⟩ → v ≠ .legC ⟨0, hc⟩ →
      G.neighborFinset v = G'.neighborFinset v := by
    intro v h0 h2k hc0
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    cases v with
    | mid p =>
      cases w with
      | legC i =>
        simp only [G, G', doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj, Fin.val_mk]
        have hp0 : p.val ≠ 0 := fun h => h0 (congrArg DS4.mid (Fin.ext h))
        have hp2k : p.val ≠ 2 * k := fun h => h2k (congrArg DS4.mid (Fin.ext h))
        simp [hp0, hp2k]
      | _ => simp [G, G', doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj]
    | legC i =>
      cases w with
      | mid p =>
        simp only [G, G', doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj]
        have hi0 : i.val ≠ 0 := fun h => hc0 (congrArg DS4.legC (Fin.ext h))
        simp [hi0]
      | _ => simp [G, G', doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj]
    | _ => cases w <;> simp [G, G', doubleStar4, ds4Adj, ds4Switched, ds4SwitchedAdj]
  have hN_mid0_G : G.neighborFinset (.mid ⟨0, by omega⟩) =
      {.mid ⟨1, by omega⟩, .legB ⟨0, hr1⟩, .legC ⟨0, hc⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false]; omega
    | legB j => simp only [G, doubleStar4, ds4Adj, DS4.legB.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, false_or, true_and]
    | legC i => simp only [G, doubleStar4, ds4Adj, DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or, true_and]
    | legD i => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legE i => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  have hN_mid0_G' : G'.neighborFinset (.mid ⟨0, by omega⟩) =
      {.mid ⟨1, by omega⟩, .legB ⟨0, hr1⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | mid q => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false]; omega
    | legB j => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.legB.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or, true_and]
    | legC i => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legD i => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legE i => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  have hN_mid2k_G : G.neighborFinset (.mid ⟨2 * k, by omega⟩) =
      {.mid ⟨2 * k - 1, by omega⟩, .mid ⟨2 * k + 1, by omega⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk]; omega
    | legB j => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legC i => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legD i => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legE i => simp only [G, doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  have hN_mid2k_G' : G'.neighborFinset (.mid ⟨2 * k, by omega⟩) =
      {.mid ⟨2 * k - 1, by omega⟩, .mid ⟨2 * k + 1, by omega⟩, .legC ⟨0, hc⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | mid q => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false]; omega
    | legB j => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legC i => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or, true_and]
    | legD i => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legE i => simp only [G', ds4Switched, ds4SwitchedAdj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  have hN_mid_inner : ∀ (p : Fin (a + 2 * k + 1)) (_hp1 : 0 < p.val) (hp2 : p.val < 2 * k),
      G.neighborFinset (.mid p) = {.mid ⟨p.val - 1, by omega⟩, .mid ⟨p.val + 1, by omega⟩} := by
    intro p hp1 hp2
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk]; omega
    | legB _ => simp only [G, doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legC _ => simp only [G, doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legD _ => simp only [G, doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
    | legE _ => simp only [G, doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
  -- Helper: Inv is preserved by adjOp G vs adjOp G'
  have hInv_adj : ∀ {f g}, Inv f g → Inv (adjOp G f) (adjOp G' g) := by
    intro f g hI
    have hge := hInv_ge hI
    -- Evaluate adjOp at mid 0 and mid (2k)
    have hadj_0_G : adjOp G f (.mid ⟨0, by omega⟩) =
        f (.mid ⟨1, by omega⟩) + f (.legB ⟨0, hr1⟩) + f (.legC ⟨0, hc⟩) := by
      unfold adjOp; rw [hN_mid0_G]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; omega
    have hadj_0_G' : adjOp G' g (.mid ⟨0, by omega⟩) =
        g (.mid ⟨1, by omega⟩) + g (.legB ⟨0, hr1⟩) := by
      unfold adjOp; rw [hN_mid0_G']
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    have hadj_2k_G : adjOp G f (.mid ⟨2 * k, by omega⟩) =
        f (.mid ⟨2 * k - 1, by omega⟩) + f (.mid ⟨2 * k + 1, by omega⟩) := by
      unfold adjOp; rw [hN_mid2k_G]
      have hne : (DS4.mid ⟨2 * k - 1, by omega⟩ : V) ≠ .mid ⟨2 * k + 1, by omega⟩ := by
        intro h; have := congrArg (fun x => match x with | .mid p => p.val | _ => 0) h; dsimp at this; omega
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    have hadj_2k_G' : adjOp G' g (.mid ⟨2 * k, by omega⟩) =
        g (.mid ⟨2 * k - 1, by omega⟩) + g (.mid ⟨2 * k + 1, by omega⟩) + g (.legC ⟨0, hc⟩) := by
      unfold adjOp; rw [hN_mid2k_G']
      have hne : (DS4.mid ⟨2 * k - 1, by omega⟩ : V) ≠ .mid ⟨2 * k + 1, by omega⟩ := by
        intro h; have := congrArg (fun x => match x with | .mid p => p.val | _ => 0) h; dsimp at this; omega
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_singleton]; omega
    have hadj_inner : ∀ (p : Fin (a + 2 * k + 1)) (_hp1 : 0 < p.val) (hp2 : p.val < 2 * k),
        adjOp G f (.mid p) = f (.mid ⟨p.val - 1, by omega⟩) + f (.mid ⟨p.val + 1, by omega⟩) ∧
        adjOp G' g (.mid p) = g (.mid ⟨p.val - 1, by omega⟩) + g (.mid ⟨p.val + 1, by omega⟩) := by
      intro p hp1 hp2
      have hne0 : (DS4.mid p : V) ≠ .mid ⟨0, by omega⟩ := fun h => by
        have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
      have hne2k : (DS4.mid p : V) ≠ .mid ⟨2 * k, by omega⟩ := fun h => by
        have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
      have hne : (DS4.mid ⟨p.val - 1, by omega⟩ : V) ≠ .mid ⟨p.val + 1, by omega⟩ := fun h => by
        have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
      have hG_eq := hN_mid_inner p hp1 hp2
      have hG'_eq : G'.neighborFinset (.mid p) = {.mid ⟨p.val - 1, by omega⟩, .mid ⟨p.val + 1, by omega⟩} := by
        rw [← hN_eq (.mid p) hne0 hne2k (by simp), hG_eq]
      constructor
      · unfold adjOp; rw [hG_eq, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      · unfold adjOp; rw [hG'_eq, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    refine ⟨?_, ?_, ?_⟩
    · -- Clause 1: pairs (mid (2k - s), mid s) for s ≤ k
      intro s
      have hs_lt := s.isLt
      by_cases hs0 : s.val = 0
      · have h_s : (⟨s.val, by omega⟩ : Fin (a + 2 * k + 1)) = ⟨0, by omega⟩ := Fin.ext hs0
        have h_2ks : (⟨2 * k - s.val, by omega⟩ : Fin (a + 2 * k + 1)) = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h_s, h_2ks, hadj_0_G, hadj_0_G', hadj_2k_G, hadj_2k_G']
        have h1 := hI.1 ⟨1, by omega⟩; simp only [Fin.val_mk] at h1
        have hphi0 := hI.2.1 ⟨0, hr1⟩
        simp only [phi, Fin.val_mk, ↓reduceIte] at hphi0
        have hc0 := hge (.legC ⟨0, hc⟩) (by intro _; simp) (by intro _; simp)
        omega
      · by_cases hsk : s.val = k
        · have h_s : (⟨s.val, by omega⟩ : Fin (a + 2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext hsk
          have h_2ks : (⟨2 * k - s.val, by omega⟩ : Fin (a + 2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h_s, h_2ks]
          have hinner := hadj_inner ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          simp only [Fin.val_mk] at hinner
          rw [hinner.1, hinner.2]
          have hkm1 := hI.1 ⟨k - 1, by omega⟩; simp only [Fin.val_mk] at hkm1
          have heq1 : (⟨2 * k - (k - 1), by omega⟩ : Fin (a + 2 * k + 1)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1] at hkm1
          omega
        · have hinner_s := hadj_inner ⟨s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hinner_r := hadj_inner ⟨2 * k - s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          simp only [Fin.val_mk] at hinner_s hinner_r
          rw [hinner_s.1, hinner_s.2, hinner_r.1, hinner_r.2]
          have hsm1 := hI.1 ⟨s.val - 1, by omega⟩; simp only [Fin.val_mk] at hsm1
          have hsp1 := hI.1 ⟨s.val + 1, by omega⟩; simp only [Fin.val_mk] at hsp1
          have heq1 : (⟨2 * k - (s.val - 1), by omega⟩ : Fin (a + 2 * k + 1)) = ⟨2 * k - s.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨2 * k - (s.val + 1), by omega⟩ : Fin (a + 2 * k + 1)) = ⟨2 * k - s.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hsm1
          rw [heq2] at hsp1
          omega
    · -- Clause 2: pairs (phi j, legB j) for j : Fin r
      intro j
      have hj_lt := j.isLt
      have hphi_eqN : G.neighborFinset (phi j) = G'.neighborFinset (phi j) := by
        refine hN_eq (phi j) ?_ ?_ ?_
        · dsimp only [phi]; split_ifs
          · intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
          · intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
          · simp
        · dsimp only [phi]; split_ifs
          · intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
          · intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
          · simp
        · dsimp only [phi]; split_ifs <;> simp
      have hB_eqN : G.neighborFinset (.legB j) = G'.neighborFinset (.legB j) :=
        hN_eq (.legB j) (by simp) (by simp) (by simp)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hr1⟩ := Fin.ext hj0
        rw [hj_eq] at hphi_eqN hB_eqN ⊢
        have hphi0_val : phi ⟨0, hr1⟩ = .mid ⟨2 * k + 1, by omega⟩ := by simp [phi]
        rw [hphi0_val] at hphi_eqN ⊢
        have h2k_in : (DS4.mid ⟨2 * k, by omega⟩ : V) ∈ G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩) := by
          rw [SimpleGraph.mem_neighborFinset]
          change (2 * k + 1) + 1 = 2 * k ∨ 2 * k + 1 = 2 * k + 1; right; rfl
        by_cases hr_eq1 : r = 1
        · have hNB0 : G.neighborFinset (.legB ⟨0, hr1⟩) = {.mid ⟨0, by omega⟩} := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            cases w with
            | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
            | legB l =>
              have := l.isLt
              simp only [reduceCtorEq, iff_false]
              change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
            | _ => simp [G, doubleStar4, ds4Adj]
          have hB_f : adjOp G f (.legB ⟨0, hr1⟩) = f (.mid ⟨0, by omega⟩) := by
            unfold adjOp; rw [hNB0, Finset.sum_singleton]
          have hB_g : adjOp G' g (.legB ⟨0, hr1⟩) = g (.mid ⟨0, by omega⟩) := by
            unfold adjOp; rw [← hB_eqN, hNB0, Finset.sum_singleton]
          have hP_f : adjOp G f (.mid ⟨2 * k + 1, by omega⟩) =
              f (.mid ⟨2 * k, by omega⟩) + ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), f w := by
            unfold adjOp; rw [Finset.add_sum_erase _ _ h2k_in]
          have hP_g : adjOp G' g (.mid ⟨2 * k + 1, by omega⟩) =
              g (.mid ⟨2 * k, by omega⟩) + ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), g w := by
            unfold adjOp; rw [← hphi_eqN, Finset.add_sum_erase _ _ h2k_in]
          have hrest : ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), f w ≤
              ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), g w := by
            refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
            · intro s hws; subst hws
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
              simp [G, doubleStar4, ds4Adj] at hmem; omega
            · intro l hwl; subst hwl
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
              simp [G, doubleStar4, ds4Adj] at hmem
          have h0 := hI.1 ⟨0, Nat.succ_pos k⟩
          simp only [Fin.val_mk, Nat.sub_zero] at h0
          rw [hB_f, hB_g, hP_f, hP_g]; omega
        · have hr_eq2 : r = 2 := by omega
          have hNB0 : G.neighborFinset (.legB ⟨0, hr1⟩) = {.mid ⟨0, by omega⟩, .legB ⟨1, by omega⟩} := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            cases w with
            | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
            | legB l =>
              have := l.isLt
              simp only [DS4.legB.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
              change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
            | _ => simp [G, doubleStar4, ds4Adj]
          have hB_f : adjOp G f (.legB ⟨0, hr1⟩) = f (.mid ⟨0, by omega⟩) + f (.legB ⟨1, by omega⟩) := by
            unfold adjOp; rw [hNB0, Finset.sum_insert (by simp), Finset.sum_singleton]
          have hB_g : adjOp G' g (.legB ⟨0, hr1⟩) = g (.mid ⟨0, by omega⟩) + g (.legB ⟨1, by omega⟩) := by
            unfold adjOp; rw [← hB_eqN, hNB0, Finset.sum_insert (by simp), Finset.sum_singleton]
          let p1 := phi ⟨1, by omega⟩
          have hp1_in : p1 ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩) := by
            rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            dsimp only [p1, phi]; simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceIte]
            split_ifs with h2
            · refine ⟨?_, ?_⟩
              · intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
              · simp [G, doubleStar4, ds4Adj]
            · refine ⟨by simp, ?_⟩
              simp [G, doubleStar4, ds4Adj]; omega
          have hP_f : adjOp G f (.mid ⟨2 * k + 1, by omega⟩) =
              f (.mid ⟨2 * k, by omega⟩) + f p1 +
              ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, f w := by
            calc adjOp G f (.mid ⟨2 * k + 1, by omega⟩)
                = f (.mid ⟨2 * k, by omega⟩) + ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), f w :=
                    (Finset.add_sum_erase _ _ h2k_in).symm
              _ = f (.mid ⟨2 * k, by omega⟩) + (f p1 + ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, f w) := by
                    rw [Finset.add_sum_erase _ _ hp1_in]
              _ = _ := by ring
          have hP_g : adjOp G' g (.mid ⟨2 * k + 1, by omega⟩) =
              g (.mid ⟨2 * k, by omega⟩) + g p1 +
              ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, g w := by
            calc adjOp G' g (.mid ⟨2 * k + 1, by omega⟩)
                = ∑ w ∈ G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩), g w := by unfold adjOp; rw [← hphi_eqN]
              _ = g (.mid ⟨2 * k, by omega⟩) + ∑ w ∈ (G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩), g w :=
                    (Finset.add_sum_erase _ _ h2k_in).symm
              _ = g (.mid ⟨2 * k, by omega⟩) + (g p1 + ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, g w) := by
                    rw [Finset.add_sum_erase _ _ hp1_in]
              _ = _ := by ring
          have hrest : ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, f w ≤
              ∑ w ∈ ((G.neighborFinset (.mid ⟨2 * k + 1, by omega⟩)).erase (.mid ⟨2 * k, by omega⟩)).erase p1, g w := by
            refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
            · intro s hws; subst hws
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
              simp [G, doubleStar4, ds4Adj] at hmem; omega
            · intro l hwl; subst hwl
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
              simp [G, doubleStar4, ds4Adj] at hmem
          have h0 := hI.1 ⟨0, Nat.succ_pos k⟩
          simp only [Fin.val_mk, Nat.sub_zero] at h0
          have h1 := hI.2.1 ⟨1, by omega⟩
          rw [hB_f, hB_g, hP_f, hP_g]
          dsimp only [p1] at h1 hrest ⊢
          omega
      · have hj1 : j.val = 1 := by omega
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj_eq] at hphi_eqN hB_eqN ⊢
        have hNB1 : G.neighborFinset (.legB ⟨1, by omega⟩) = {.legB ⟨0, hr1⟩} := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          cases w with
          | mid q => simp [G, doubleStar4, ds4Adj]
          | legB l => have := l.isLt; simp only [G, doubleStar4, ds4Adj, DS4.legB.injEq, Fin.ext_iff, Fin.val_mk]; omega
          | _ => simp [G, doubleStar4, ds4Adj]
        have hB_f : adjOp G f (.legB ⟨1, by omega⟩) = f (.legB ⟨0, hr1⟩) := by
          unfold adjOp; rw [hNB1, Finset.sum_singleton]
        have hB_g : adjOp G' g (.legB ⟨1, by omega⟩) = g (.legB ⟨0, hr1⟩) := by
          unfold adjOp; rw [← hB_eqN, hNB1, Finset.sum_singleton]
        have hp0_in : phi ⟨0, hr1⟩ ∈ G.neighborFinset (phi ⟨1, by omega⟩) := by
          rw [SimpleGraph.mem_neighborFinset]
          simp only [phi, Fin.val_mk, ↓reduceIte, Nat.one_ne_zero]
          split_ifs with h2
          · simp [G, doubleStar4, ds4Adj]
          · simp [G, doubleStar4, ds4Adj]; omega
        have hP_f : adjOp G f (phi ⟨1, by omega⟩) =
            f (phi ⟨0, hr1⟩) + ∑ w ∈ (G.neighborFinset (phi ⟨1, by omega⟩)).erase (phi ⟨0, hr1⟩), f w := by
          unfold adjOp; rw [Finset.add_sum_erase _ _ hp0_in]
        have hP_g : adjOp G' g (phi ⟨1, by omega⟩) =
            g (phi ⟨0, hr1⟩) + ∑ w ∈ (G.neighborFinset (phi ⟨1, by omega⟩)).erase (phi ⟨0, hr1⟩), g w := by
          unfold adjOp; rw [← hphi_eqN, Finset.add_sum_erase _ _ hp0_in]
        have hrest : ∑ w ∈ (G.neighborFinset (phi ⟨1, by omega⟩)).erase (phi ⟨0, hr1⟩), f w ≤
            ∑ w ∈ (G.neighborFinset (phi ⟨1, by omega⟩)).erase (phi ⟨0, hr1⟩), g w := by
          refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
          · intro s hws; subst hws
            have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
            dsimp only [phi] at hmem; simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceIte] at hmem
            split_ifs at hmem <;> (simp [G, doubleStar4, ds4Adj] at hmem; omega)
          · intro l hwl; subst hwl
            have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
            dsimp only [phi] at hmem; simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceIte] at hmem
            split_ifs at hmem <;> simp [G, doubleStar4, ds4Adj] at hmem
        have h0 := hI.2.1 ⟨0, hr1⟩
        rw [hB_f, hB_g, hP_f, hP_g]; omega
    · -- Clause 3: all v not in {mid 0..k} ∪ {legB _}
      intro v hv1 hv2
      cases v with
      | mid p =>
        have hp_gt : k < p.val := by
          by_contra hle
          exact hv1 ⟨p.val, by omega⟩ (by congr 1)
        by_cases hp_lt : p.val < 2 * k
        · have hinner := hadj_inner p (by omega) hp_lt
          rw [hinner.1, hinner.2]
          have h1 := hI.1 ⟨2 * k - p.val - 1, by omega⟩; simp only [Fin.val_mk] at h1
          have h2 := hI.1 ⟨2 * k - p.val + 1, by omega⟩; simp only [Fin.val_mk] at h2
          have heq1 : (⟨2 * k - (2 * k - p.val - 1), by omega⟩ : Fin (a + 2 * k + 1)) = ⟨p.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨2 * k - (2 * k - p.val + 1), by omega⟩ : Fin (a + 2 * k + 1)) = ⟨p.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at h1; rw [heq2] at h2
          omega
        · by_cases hp2k : p.val = 2 * k
          · have hp_eq : p = ⟨2 * k, by omega⟩ := Fin.ext hp2k
            rw [hp_eq, hadj_2k_G, hadj_2k_G']
            have h1 := hI.1 ⟨1, by omega⟩; simp only [Fin.val_mk] at h1
            have hphi0 := hI.2.1 ⟨0, hr1⟩
            simp only [phi, Fin.val_mk, ↓reduceIte] at hphi0
            omega
          · have hne0 : (DS4.mid p : V) ≠ .mid ⟨0, by omega⟩ := fun h => by
              have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
            have hne2k : (DS4.mid p : V) ≠ .mid ⟨2 * k, by omega⟩ := fun h => by
              have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
            unfold adjOp; rw [← hN_eq (.mid p) hne0 hne2k (by simp)]
            refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
            · intro s hws; subst hws
              have := s.isLt
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
              simp [G, doubleStar4, ds4Adj] at hmem; omega
            · intro l hwl; subst hwl
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
              simp only [G, doubleStar4, ds4Adj] at hmem; omega
      | legB j => exact absurd rfl (hv2 j)
      | legC i =>
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, hc⟩ := Fin.ext hi0
          rw [hi_eq]
          have h0 := hI.1 ⟨0, Nat.succ_pos k⟩
          simp only [Fin.val_mk, Nat.sub_zero] at h0
          by_cases hc1 : c = 1
          · have hNG : G.neighborFinset (.legC ⟨0, hc⟩) = {.mid ⟨0, by omega⟩} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              cases w with
              | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
              | legC l =>
                have := l.isLt
                simp only [reduceCtorEq, iff_false]
                change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
              | _ => simp [G, doubleStar4, ds4Adj]
            have hNG' : G'.neighborFinset (.legC ⟨0, hc⟩) = {.mid ⟨2 * k, by omega⟩} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              cases w with
              | mid q => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
              | legC l =>
                have := l.isLt
                simp only [reduceCtorEq, iff_false]
                change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
              | _ => simp [G', ds4Switched, ds4SwitchedAdj]
            unfold adjOp; rw [hNG, hNG', Finset.sum_singleton, Finset.sum_singleton]; exact h0.2.2
          · have hNG : G.neighborFinset (.legC ⟨0, hc⟩) = {.mid ⟨0, by omega⟩, .legC ⟨1, by omega⟩} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
              cases w with
              | mid q => simp only [G, doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
              | legC l =>
                have := l.isLt
                simp only [DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
                change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
              | _ => simp [G, doubleStar4, ds4Adj]
            have hNG' : G'.neighborFinset (.legC ⟨0, hc⟩) = {.mid ⟨2 * k, by omega⟩, .legC ⟨1, by omega⟩} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
              cases w with
              | mid q => simp only [G', ds4Switched, ds4SwitchedAdj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
              | legC l =>
                have := l.isLt
                simp only [DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
                change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
              | _ => simp [G', ds4Switched, ds4SwitchedAdj]
            have hc1_ge := hge (.legC ⟨1, by omega⟩) (by intro _; simp) (by intro _; simp)
            unfold adjOp
            rw [hNG, hNG', Finset.sum_insert (by simp), Finset.sum_singleton,
              Finset.sum_insert (by simp), Finset.sum_singleton]
            omega
        · have hne : (DS4.legC i : V) ≠ .legC ⟨0, hc⟩ := fun h => by
            have := congrArg (fun x => match x with | .legC l => l.val | _ => 0) h; dsimp at this; omega
          unfold adjOp; rw [← hN_eq (.legC i) (by simp) (by simp) hne]
          refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
          · intro s hws; subst hws
            have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
            simp [G, doubleStar4, ds4Adj] at hmem; omega
          · intro l hwl; subst hwl
            have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
            simp [G, doubleStar4, ds4Adj] at hmem
      | legD i =>
        unfold adjOp; rw [← hN_eq (.legD i) (by simp) (by simp) (by simp)]
        refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
        · intro s hws; subst hws
          have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
          simp [G, doubleStar4, ds4Adj] at hmem; omega
        · intro l hwl; subst hwl
          have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
          simp [G, doubleStar4, ds4Adj] at hmem
      | legE i =>
        unfold adjOp; rw [← hN_eq (.legE i) (by simp) (by simp) (by simp)]
        refine Finset.sum_le_sum fun w hw => hge w ?_ ?_
        · intro s hws; subst hws
          have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
          simp [G, doubleStar4, ds4Adj] at hmem; omega
        · intro l hwl; subst hwl
          have hmem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
          simp [G, doubleStar4, ds4Adj] at hmem
  -- Induction on RTree size: Inv (u.homVec G) (u.homVec G')
  have hmain : ∀ m : ℕ, ∀ u : RTree, u.size ≤ m → Inv (u.homVec G) (u.homVec G') := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u hu
      cases u with
      | node cs =>
        have hsz_lt : ∀ u' ∈ cs, u'.size < m := fun u' hu' => by
          have hmem : u'.size ≤ (cs.map RTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨u', hu', rfl⟩)
          simp only [RTree.size] at hu; omega
        have hch : ∀ u' ∈ cs, Inv (adjOp G (u'.homVec G)) (adjOp G' (u'.homVec G')) :=
          fun u' hu' => hInv_adj (ih u'.size (hsz_lt u' hu') u' le_rfl)
        clear ih hsz_lt hu
        have hgen_prod : ∀ (F Gf : RTree → V → ℕ) (l : List RTree),
            (∀ u' ∈ l, Inv (F u') (Gf u')) →
            Inv (fun v => (l.map fun u' => F u' v).prod)
                (fun v => (l.map fun u' => Gf u' v).prod) := by
          intro F Gf l hl
          induction l with
          | nil =>
            refine ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩
          | cons hd_t l' ihl =>
            have hhd_inv : Inv (F hd_t) (Gf hd_t) := hl hd_t (List.mem_cons_self ..)
            have hl'_inv := ihl fun x hx => hl x (List.mem_cons_of_mem hd_t hx)
            have hmul := hInv_mul (F hd_t) (Gf hd_t)
              (fun v => (l'.map fun u' => F u' v).prod)
              (fun v => (l'.map fun u' => Gf u' v).prod)
              hhd_inv hl'_inv
            simpa only [List.map_cons, List.prod_cons] using hmul
        have hEqG : RTree.homVec G (.node cs) = fun v => (cs.map fun u' => adjOp G (u'.homVec G) v).prod := by
          funext v; rw [RTree.homVec]; rfl
        have hEqG' : RTree.homVec G' (.node cs) = fun v => (cs.map fun u' => adjOp G' (u'.homVec G') v).prod := by
          funext v; rw [RTree.homVec]; rfl
        rw [hEqG, hEqG']
        exact hgen_prod (fun u' => adjOp G (u'.homVec G)) (fun u' => adjOp G' (u'.homVec G')) cs hch
  have hI := hmain t.size t le_rfl
  -- Sum over V by involution pairing: (mid s ↔ mid (2k - s)) for s < k, (legB j ↔ phi j) for j < r, rest fixed
  let f := t.homVec G
  let g := t.homVec G'
  change Inv f g at hI
  have hsum_le : ∑ v : V, f v ≤ ∑ v : V, g v := by
    let σ : V → V := fun
      | .mid p =>
          if h1 : p.val < 2 * k + 1 then .mid ⟨2 * k - p.val, by omega⟩
          else if h2 : p.val = 2 * k + 1 then .legB ⟨0, hr1⟩
          else if h3 : r = 2 ∧ 2 ≤ a ∧ p.val = 2 * k + 2 then .legB ⟨1, by omega⟩
          else .mid p
      | .legB j => phi j
      | .legC i => .legC i
      | .legD i =>
          if h4 : r = 2 ∧ ¬ (2 ≤ a) ∧ i.val = 0 then .legB ⟨1, by omega⟩
          else .legD i
      | .legE i => .legE i
    have hσ_inv : ∀ v : V, σ (σ v) = v := by
      intro v
      cases v with
      | mid p =>
        by_cases h1 : p.val < 2 * k + 1
        · dsimp only [σ]; rw [dif_pos h1]; dsimp only [σ]; rw [dif_pos (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · by_cases h2 : p.val = 2 * k + 1
          · dsimp only [σ]; rw [dif_neg h1, dif_pos h2]; dsimp only [σ, phi]
            simp only [↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
          · by_cases h3 : r = 2 ∧ 2 ≤ a ∧ p.val = 2 * k + 2
            · dsimp only [σ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only [σ, phi]
              simp only [Nat.one_ne_zero, ↓reduceIte, h3.2.1, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            · dsimp only [σ]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
              dsimp only [σ]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
      | legB j =>
        by_cases hj0 : j.val = 0
        · dsimp only [σ, phi]; rw [if_pos hj0]; dsimp only [σ]
          rw [dif_neg (by omega), dif_pos rfl]
          congr 1; apply Fin.ext; dsimp; omega
        · have hj1 : j.val = 1 := by have := j.isLt; omega
          have hr2' : r = 2 := by have := j.isLt; omega
          by_cases ha2 : 2 ≤ a
          · dsimp only [σ, phi]; rw [if_neg hj0, dif_pos ha2]; dsimp only [σ]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hr2', ha2, rfl⟩]
            congr 1; apply Fin.ext; dsimp; omega
          · dsimp only [σ, phi]; rw [if_neg hj0, dif_neg ha2]; dsimp only [σ]
            rw [dif_pos ⟨hr2', ha2, rfl⟩]
            congr 1; apply Fin.ext; dsimp; omega
      | legC _ => rfl
      | legD i =>
        by_cases h4 : r = 2 ∧ ¬ (2 ≤ a) ∧ i.val = 0
        · dsimp only [σ]; rw [dif_pos h4]; dsimp only [σ, phi]
          simp only [Fin.val_mk, Nat.one_ne_zero, ↓reduceIte, h4.2.1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        · dsimp only [σ]; rw [dif_neg h4]; dsimp only [σ]; rw [dif_neg h4]
      | legE _ => rfl
    have hσ_bij : Function.Bijective σ := Function.involutive_iff_iter_2_eq_id.mpr (funext hσ_inv) |>.bijective
    have hpair_le : ∀ v : V, f v + f (σ v) ≤ g v + g (σ v) := by
      intro v
      cases v with
      | mid p =>
        by_cases h1 : p.val < 2 * k + 1
        · dsimp only [σ]; rw [dif_pos h1]
          by_cases hpk : p.val ≤ k
          · have h := hI.1 ⟨p.val, by omega⟩; simp only [Fin.val_mk] at h
            have heq : (⟨p.val, by omega⟩ : Fin (a + 2 * k + 1)) = p := Fin.ext rfl
            rw [heq] at h; omega
          · have h := hI.1 ⟨2 * k - p.val, by omega⟩; simp only [Fin.val_mk] at h
            have heq : (⟨2 * k - (2 * k - p.val), by omega⟩ : Fin (a + 2 * k + 1)) = p := Fin.ext (by dsimp; omega)
            rw [heq] at h; omega
        · by_cases h2 : p.val = 2 * k + 1
          · dsimp only [σ]; rw [dif_neg h1, dif_pos h2]
            have h := hI.2.1 ⟨0, hr1⟩
            have hp_eq : DS4.mid p = phi ⟨0, hr1⟩ := by
              simp only [phi, Fin.val_mk, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
            rw [hp_eq]; exact h.1
          · by_cases h3 : r = 2 ∧ 2 ≤ a ∧ p.val = 2 * k + 2
            · dsimp only [σ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
              have h := hI.2.1 ⟨1, by omega⟩
              have hp_eq : DS4.mid p = phi ⟨1, by omega⟩ := by
                simp only [phi, Fin.val_mk, Nat.one_ne_zero, ↓reduceIte, h3.2.1, ↓reduceDIte]
                congr 1; apply Fin.ext; dsimp; omega
              rw [hp_eq]; exact h.1
            · dsimp only [σ]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
              have h := hInv_ge hI (.mid p) (fun s heq => by
                have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) heq; dsimp at this; omega)
                (by intro _; simp)
              omega
      | legB j =>
        dsimp only [σ]
        have h := hI.2.1 j; omega
      | legC i =>
        dsimp only [σ]
        have h := hInv_ge hI (.legC i) (by intro _; simp) (by intro _; simp); omega
      | legD i =>
        by_cases h4 : r = 2 ∧ ¬ (2 ≤ a) ∧ i.val = 0
        · dsimp only [σ]; rw [dif_pos h4]
          have h := hI.2.1 ⟨1, by omega⟩
          have hd_eq : DS4.legD i = phi ⟨1, by omega⟩ := by
            simp only [phi, Fin.val_mk, Nat.one_ne_zero, ↓reduceIte, h4.2.1, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          rw [hd_eq]; exact h.1
        · dsimp only [σ]; rw [dif_neg h4]
          have h := hInv_ge hI (.legD i) (by intro _; simp) (by intro _; simp); omega
      | legE i =>
        dsimp only [σ]
        have h := hInv_ge hI (.legE i) (by intro _; simp) (by intro _; simp); omega
    have h2 : 2 * ∑ v : V, f v ≤ 2 * ∑ v : V, g v := by
      have hf2 : 2 * ∑ v : V, f v = ∑ v : V, (f v + f (σ v)) := by
        rw [Finset.sum_add_distrib, Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]; omega
      have hg2 : 2 * ∑ v : V, g v = ∑ v : V, (g v + g (σ v)) := by
        rw [Finset.sum_add_distrib, Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]; omega
      rw [hf2, hg2]
      exact Finset.sum_le_sum fun v _ => hpair_le v
    omega
  exact hsum_le

lemma hom_ls_switch_ds4 {m a k r c d e : ℕ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree)
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    hom H (doubleStar4 (a + 2 * k) r c d e) ≤ hom H (doubleStar4 a (2 * k + r) c d e) := by
  have h1 : hom H (ds4Switched a k r c d e) = hom H (doubleStar4 a (2 * k + r) c d e) :=
    hom_congr SimpleGraph.Iso.refl (ds4Switched_iso hk)
  rw [← h1]
  rcases exists_rtree_of_isTree m H hH (Fintype.card_fin m) ⟨0, by omega⟩ with ⟨t, _, _, ht_hv⟩
  rw [hom_eq_sum_homRoot H ⟨0, by omega⟩, hom_eq_sum_homRoot H ⟨0, by omega⟩]
  have hL : (∑ x : DS4 (a + 2 * k) r c d e, homRoot H ⟨0, by omega⟩ (doubleStar4 (a + 2 * k) r c d e) x) =
      t.hom (doubleStar4 (a + 2 * k) r c d e) := by
    unfold RTree.hom; exact Finset.sum_congr rfl fun x _ => (ht_hv _ x).symm
  have hR : (∑ x : DS4 (a + 2 * k) r c d e, homRoot H ⟨0, by omega⟩ (ds4Switched a k r c d e) x) =
      t.hom (ds4Switched a k r c d e) := by
    unfold RTree.hom; exact Finset.sum_congr rfl fun x _ => (ht_hv _ x).symm
  rw [hL, hR]
  exact rtree_ls_switch_ds4 ha hk hr1 hr2 hc hd he t

-- Reduce all 4 legs of doubleStar4 to ∈ {1, 2} in 4 one-step reductions!
lemma hom_ds4_reduce_one_leg {m a b c d e : ℕ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ b' ≤ 2 ∧ a' + b' = a + b ∧
      hom H (doubleStar4 a' b' c d e) ≤ hom H (doubleStar4 a b c d e) := by
  by_cases hb2 : b ≤ 2
  · exact ⟨a, b, ha, hb, hb2, rfl, le_rfl⟩
  · let r := if b % 2 = 1 then 1 else 2
    let k := (b - r) / 2
    have hr1 : 1 ≤ r := by dsimp [r]; split_ifs <;> omega
    have hr2 : r ≤ 2 := by dsimp [r]; split_ifs <;> omega
    have hk : 1 ≤ k := by dsimp [k, r]; split_ifs <;> omega
    have hbeq : 2 * k + r = b := by dsimp [k, r]; split_ifs <;> omega
    refine ⟨a + 2 * k, r, by omega, hr1, hr2, by omega, ?_⟩
    rw [← hbeq]
    exact hom_ls_switch_ds4 hm hH ha hk hr1 hr2 hc hd he

lemma hom_ds4_reduce_all_legs {m a b c d e : ℕ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃ a' b' c' d' e' : ℕ,
      1 ≤ a' ∧ 1 ≤ b' ∧ b' ≤ 2 ∧ 1 ≤ c' ∧ c' ≤ 2 ∧ 1 ≤ d' ∧ d' ≤ 2 ∧ 1 ≤ e' ∧ e' ≤ 2 ∧
      a' + b' + c' + d' + e' = a + b + c + d + e ∧
      hom H (doubleStar4 a' b' c' d' e') ≤ hom H (doubleStar4 a b c d e) := by
  rcases hom_ds4_reduce_one_leg hm hH ha hb hc hd he with ⟨a1, b', ha1, hb'1, hb'2, hsum1, hle1⟩
  rcases hom_ds4_reduce_one_leg hm hH ha1 hc hb'1 hd he with ⟨a2, c', ha2, hc'1, hc'2, hsum2, hle2⟩
  have hle2' : hom H (doubleStar4 a2 b' c' d e) ≤ hom H (doubleStar4 a1 b' c d e) := by
    rw [hom_congr SimpleGraph.Iso.refl (ds4_swap_bc a2 b' c' d e),
      hom_congr SimpleGraph.Iso.refl (ds4_swap_bc a1 b' c d e)]
    exact hle2
  rcases hom_ds4_reduce_one_leg hm hH ha2 hd he hb'1 hc'1 with ⟨a3, d', ha3, hd'1, hd'2, hsum3, hle3⟩
  have hle3' : hom H (doubleStar4 a3 b' c' d' e) ≤ hom H (doubleStar4 a2 b' c' d e) := by
    rw [hom_congr SimpleGraph.Iso.refl (ds4_flip a3 b' c' d' e),
      hom_congr SimpleGraph.Iso.refl (ds4_flip a2 b' c' d e)]
    exact hle3
  rcases hom_ds4_reduce_one_leg hm hH ha3 he hd'1 hb'1 hc'1 with ⟨a4, e', ha4, he'1, he'2, hsum4, hle4⟩
  have hle4' : hom H (doubleStar4 a4 b' c' d' e') ≤ hom H (doubleStar4 a3 b' c' d' e) := by
    rw [hom_congr SimpleGraph.Iso.refl ((ds4_flip a4 b' c' d' e').trans (ds4_swap_bc a4 d' e' b' c')),
      hom_congr SimpleGraph.Iso.refl ((ds4_flip a3 b' c' d' e).trans (ds4_swap_bc a3 d' e b' c'))]
    exact hle4
  exact ⟨a4, b', c', d', e', ha4, hb'1, hb'2, hc'1, hc'2, hd'1, hd'2, he'1, he'2, by omega,
    hle4'.trans (hle3'.trans (hle2'.trans hle1))⟩

/-! ### Module E4: Two-deg-3 Decomposition and Base-Case Double-Star Bounds -/

lemma treeComp_subset_other {α : Type*} [DecidableEq α] {T : SimpleGraph α} (hT : T.IsTree)
    {x y ux uy w : α} (hxux : T.Adj x ux) (hxw : T.Adj x w) (hw_ne : w ≠ ux)
    (hy_ux : y ∈ treeComp hT x ux) (hyuy : T.Adj y uy) (hx_uy : x ∈ treeComp hT y uy)
    {z : α} (hz : z ∈ treeComp hT x w) : z ∈ treeComp hT y uy := by
  have hy_ne_x : y ≠ x := fun h => root_not_mem_treeComp hT x ux (h ▸ hy_ux)
  have hy_not_w : y ∉ treeComp hT x w := by
    intro hyw
    rcases exists_unique_treeComp hT hy_ne_x with ⟨u0, _, huniq⟩
    exact hw_ne ((huniq w ⟨hxw, hyw⟩).trans (huniq ux ⟨hxux, hy_ux⟩).symm)
  have hy_not_wz : y ∉ (treePath hT w z).support :=
    fun h => hy_not_w (treeComp_of_mem_support hT hz h)
  have hy_not_uyx : y ∉ (treePath hT uy x).support := hx_uy
  let p : T.Walk uy z := (treePath hT uy x).append (SimpleGraph.Walk.cons hxw (treePath hT w z))
  have hy_not_p : y ∉ p.support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
    · exact hy_not_uyx h1
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with h2 | h2
      · exact hy_ne_x h2
      · exact hy_not_wz h2
  have hpath_eq : p.toPath.1 = treePath hT uy z := treePath_eq hT p.toPath.1 p.toPath.2
  simp only [treeComp, Set.mem_ofPred_eq, ← hpath_eq]
  exact fun h => hy_not_p (SimpleGraph.Walk.support_toPath_subset_support p h)

lemma treeComp_disjoint_root {α : Type*} [DecidableEq α] {T : SimpleGraph α} (hT : T.IsTree)
    {r u1 u2 : α} (hu1 : T.Adj r u1) (hu2 : T.Adj r u2) (hne : u1 ≠ u2)
    {z : α} (hz1 : z ∈ treeComp hT r u1) : z ∉ treeComp hT r u2 := by
  intro hz2
  have hzr : z ≠ r := fun h => root_not_mem_treeComp hT r u1 (h ▸ hz1)
  rcases exists_unique_treeComp hT hzr with ⟨u0, _, huniq⟩
  exact hne ((huniq u1 ⟨hu1, hz1⟩).trans (huniq u2 ⟨hu2, hz2⟩).symm)

open Classical in
lemma isTree_two_deg3_iso_ds4 {n : ℕ} (hn : 6 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree)
    (hx : ∃ x y : Fin n, x ≠ y ∧ T.degree x = 3 ∧ T.degree y = 3 ∧
      ∀ v : Fin n, v ≠ x → v ≠ y → T.degree v ≤ 2) :
    ∃ a b c d e : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧
      a + 1 + b + c + d + e = n ∧ Nonempty (T ≃g doubleStar4 a b c d e) := by
  rcases hx with ⟨x, y, hxy, hdx, hdy, hdeg_other⟩
  rcases exists_unique_treeComp hT hxy.symm with ⟨ux, ⟨hxux, hy_ux⟩, _⟩
  rcases exists_unique_treeComp hT hxy with ⟨uy, ⟨hyuy, hx_uy⟩, _⟩
  have hux_mem : ux ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x ux).mpr hxux
  have huy_mem : uy ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y uy).mpr hyuy
  have hcard_x : ((T.neighborFinset x).erase ux).card = 2 := by
    rw [Finset.card_erase_of_mem hux_mem, SimpleGraph.card_neighborFinset_eq_degree, hdx]
  have hcard_y : ((T.neighborFinset y).erase uy).card = 2 := by
    rw [Finset.card_erase_of_mem huy_mem, SimpleGraph.card_neighborFinset_eq_degree, hdy]
  rcases Finset.card_eq_two.mp hcard_x with ⟨w1, w2, hw12, hset_x'⟩
  rcases Finset.card_eq_two.mp hcard_y with ⟨w3, w4, hw34, hset_y'⟩
  have hw1_er : w1 ∈ (T.neighborFinset x).erase ux := by rw [hset_x']; simp
  have hw2_er : w2 ∈ (T.neighborFinset x).erase ux := by rw [hset_x']; simp
  have hw3_er : w3 ∈ (T.neighborFinset y).erase uy := by rw [hset_y']; simp
  have hw4_er : w4 ∈ (T.neighborFinset y).erase uy := by rw [hset_y']; simp
  have hw1_ne : w1 ≠ ux := (Finset.mem_erase.mp hw1_er).1
  have hw2_ne : w2 ≠ ux := (Finset.mem_erase.mp hw2_er).1
  have hw3_ne : w3 ≠ uy := (Finset.mem_erase.mp hw3_er).1
  have hw4_ne : w4 ≠ uy := (Finset.mem_erase.mp hw4_er).1
  have hxw1 : T.Adj x w1 := (SimpleGraph.mem_neighborFinset T x w1).mp (Finset.mem_erase.mp hw1_er).2
  have hxw2 : T.Adj x w2 := (SimpleGraph.mem_neighborFinset T x w2).mp (Finset.mem_erase.mp hw2_er).2
  have hyw3 : T.Adj y w3 := (SimpleGraph.mem_neighborFinset T y w3).mp (Finset.mem_erase.mp hw3_er).2
  have hyw4 : T.Adj y w4 := (SimpleGraph.mem_neighborFinset T y w4).mp (Finset.mem_erase.mp hw4_er).2
  have hset_x : T.neighborFinset x = {ux, w1, w2} := by
    rw [← Finset.insert_erase hux_mem, hset_x']
  have hset_y : T.neighborFinset y = {uy, w3, w4} := by
    rw [← Finset.insert_erase huy_mem, hset_y']
  let LB := treeComp hT x w1
  let LC := treeComp hT x w2
  let LD := treeComp hT y w3
  let LE := treeComp hT y w4
  let M : Set (Fin n) := {v | v ∉ LB ∧ v ∉ LC ∧ v ∉ LD ∧ v ∉ LE}
  have hLB_sub : ∀ {z}, z ∈ LB → z ∈ treeComp hT y uy :=
    fun hz => treeComp_subset_other hT hxux hxw1 hw1_ne hy_ux hyuy hx_uy hz
  have hLC_sub : ∀ {z}, z ∈ LC → z ∈ treeComp hT y uy :=
    fun hz => treeComp_subset_other hT hxux hxw2 hw2_ne hy_ux hyuy hx_uy hz
  have hLD_sub : ∀ {z}, z ∈ LD → z ∈ treeComp hT x ux :=
    fun hz => treeComp_subset_other hT hyuy hyw3 hw3_ne hx_uy hxux hy_ux hz
  have hLE_sub : ∀ {z}, z ∈ LE → z ∈ treeComp hT x ux :=
    fun hz => treeComp_subset_other hT hyuy hyw4 hw4_ne hx_uy hxux hy_ux hz
  -- Pairwise disjointness of LB, LC, LD, LE
  have hdisj_BC : ∀ {z}, z ∈ LB → z ∉ LC := fun hz => treeComp_disjoint_root hT hxw1 hxw2 hw12 hz
  have hdisj_DE : ∀ {z}, z ∈ LD → z ∉ LE := fun hz => treeComp_disjoint_root hT hyw3 hyw4 hw34 hz
  have hdisj_BD : ∀ {z}, z ∈ LB → z ∉ LD := fun hz => treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm (hLB_sub hz)
  have hdisj_BE : ∀ {z}, z ∈ LB → z ∉ LE := fun hz => treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm (hLB_sub hz)
  have hdisj_CD : ∀ {z}, z ∈ LC → z ∉ LD := fun hz => treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm (hLC_sub hz)
  have hdisj_CE : ∀ {z}, z ∈ LC → z ∉ LE := fun hz => treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm (hLC_sub hz)
  have hxM : x ∈ M :=
    ⟨root_not_mem_treeComp hT x w1, root_not_mem_treeComp hT x w2,
     treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm hx_uy,
     treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm hx_uy⟩
  have hyM : y ∈ M :=
    ⟨treeComp_disjoint_root hT hxux hxw1 hw1_ne.symm hy_ux,
     treeComp_disjoint_root hT hxux hxw2 hw2_ne.symm hy_ux,
     root_not_mem_treeComp hT y w3, root_not_mem_treeComp hT y w4⟩
  have hM_ux : ∀ {v}, v ∈ M → v ≠ x → v ∈ treeComp hT x ux := by
    intro v hvM hvx
    rcases exists_unique_treeComp hT hvx with ⟨u, ⟨hxu, hvu⟩, _⟩
    have hu_in : u ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x u).mpr hxu
    rw [hset_x, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact hvu
    · exact absurd hvu hvM.1
    · exact absurd hvu hvM.2.1
  have hM_uy : ∀ {v}, v ∈ M → v ≠ y → v ∈ treeComp hT y uy := by
    intro v hvM hvy
    rcases exists_unique_treeComp hT hvy with ⟨u, ⟨hyu, hvu⟩, _⟩
    have hu_in : u ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y u).mpr hyu
    rw [hset_y, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact hvu
    · exact absurd hvu hvM.2.2.1
    · exact absurd hvu hvM.2.2.2
  -- T.induce M is a tree!
  have hM_isTree : (T.induce M).IsTree := by
    have : Nonempty M := ⟨⟨x, hxM⟩⟩
    refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
    · intro ⟨u, hu⟩ ⟨v, hv⟩
      have hreach : ∀ z (hz : z ∈ M), (T.induce M).Reachable ⟨x, hxM⟩ ⟨z, hz⟩ := by
        intro z hz
        have hsub : ∀ w ∈ (treePath hT x z).support, w ∈ M := by
          intro w hw
          have hw_not_BC : w ∉ LB ∧ w ∉ LC := by
            by_cases hzx : z = x
            · subst z
              have hnil : treePath hT x x = SimpleGraph.Walk.nil := (treePath_eq hT .nil SimpleGraph.Walk.IsPath.nil).symm
              rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
              subst hw; exact ⟨hxM.1, hxM.2.1⟩
            · have hz_ux : z ∈ treeComp hT x ux := hM_ux hz hzx
              have hcons : SimpleGraph.Walk.cons hxux (treePath hT ux z) = treePath hT x z :=
                treePath_eq hT _ (SimpleGraph.Walk.IsPath.cons (treePath_isPath hT ux z) hz_ux)
              rw [← hcons, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact ⟨hxM.1, hxM.2.1⟩
              · have hw_ux := treeComp_of_mem_support hT hz_ux hw'
                exact ⟨treeComp_disjoint_root hT hxux hxw1 hw1_ne.symm hw_ux,
                       treeComp_disjoint_root hT hxux hxw2 hw2_ne.symm hw_ux⟩
          have hw_not_DE : w ∉ LD ∧ w ∉ LE := by
            by_cases hzy : z = y
            · subst z
              have hcons : (SimpleGraph.Walk.cons hyuy (treePath hT uy x)).reverse = treePath hT x y :=
                treePath_eq hT _ (SimpleGraph.Walk.IsPath.reverse (SimpleGraph.Walk.IsPath.cons (treePath_isPath hT uy x) hx_uy))
              rw [← hcons, SimpleGraph.Walk.support_reverse, List.mem_reverse,
                SimpleGraph.Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact ⟨hyM.2.2.1, hyM.2.2.2⟩
              · have hw_uy := treeComp_of_mem_support hT hx_uy hw'
                exact ⟨treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm hw_uy,
                       treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm hw_uy⟩
            · have hz_uy : z ∈ treeComp hT y uy := hM_uy hz hzy
              let p := (treePath hT uy x).reverse.append (treePath hT uy z)
              have hpeq : p.toPath.1 = treePath hT x z := treePath_eq hT p.toPath.1 p.toPath.2
              rw [← hpeq] at hw
              have hw_p := SimpleGraph.Walk.support_toPath_subset_support p hw
              rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw_p with hw1 | hw2
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
                have hw_uy := treeComp_of_mem_support hT hx_uy hw1
                exact ⟨treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm hw_uy,
                       treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm hw_uy⟩
              · have hw_uy := treeComp_of_mem_support hT hz_uy hw2
                exact ⟨treeComp_disjoint_root hT hyuy hyw3 hw3_ne.symm hw_uy,
                       treeComp_disjoint_root hT hyuy hyw4 hw4_ne.symm hw_uy⟩
          exact ⟨hw_not_BC.1, hw_not_BC.2, hw_not_DE.1, hw_not_DE.2⟩
        exact ⟨(treePath hT x z).induce M hsub⟩
      exact (hreach u hu).symm.trans (hreach v hv)
    · intro v c hc
      have hmap : (c.map (SimpleGraph.Embedding.induce (G := T) M).toHom).IsCycle :=
        hc.map (SimpleGraph.Embedding.induce (G := T) M).injective
      exact hT.isAcyclic _ hmap
  -- Degrees in T.induce M
  have hM_deg_le : ∀ v : M, (T.induce M).degree v ≤ T.degree v.1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
  have hM_deg_x : (T.induce M).degree ⟨x, hxM⟩ ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((T.induce M).neighborFinset ⟨x, hxM⟩).image Subtype.val ⊆ {ux} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have hadj : T.Adj x w.1 := (SimpleGraph.mem_neighborFinset (T.induce M) ⟨x, hxM⟩ w).mp hw
      have hmem : w.1 ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x w.1).mpr hadj
      rw [hset_x, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Finset.mem_singleton.mpr h
      · exact absurd (h ▸ self_mem_treeComp hT hxw1) w.2.1
      · exact absurd (h ▸ self_mem_treeComp hT hxw2) w.2.2.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at hc
    exact hc
  have hM_deg_y : (T.induce M).degree ⟨y, hyM⟩ ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((T.induce M).neighborFinset ⟨y, hyM⟩).image Subtype.val ⊆ {uy} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have hadj : T.Adj y w.1 := (SimpleGraph.mem_neighborFinset (T.induce M) ⟨y, hyM⟩ w).mp hw
      have hmem : w.1 ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y w.1).mpr hadj
      rw [hset_y, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Finset.mem_singleton.mpr h
      · exact absurd (h ▸ self_mem_treeComp hT hyw3) w.2.2.2.1
      · exact absurd (h ▸ self_mem_treeComp hT hyw4) w.2.2.2.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at hc
    exact hc
  have hM_deg_all : ∀ v : M, (T.induce M).degree v ≤ 2 := by
    intro v
    by_cases hvx : v.1 = x
    · have : v = ⟨x, hxM⟩ := Subtype.ext hvx; rw [this]; omega
    · by_cases hvy : v.1 = y
      · have : v = ⟨y, hyM⟩ := Subtype.ext hvy; rw [this]; omega
      · exact (hM_deg_le v).trans (hdeg_other v.1 hvx hvy)
  -- Path isomorphisms for M and the 4 legs
  have hM_card_ge2 : 2 ≤ Fintype.card M := by
    have hne : (⟨x, hxM⟩ : M) ≠ ⟨y, hyM⟩ := fun h => hxy (congrArg Subtype.val h)
    have h2 : ({⟨x, hxM⟩, ⟨y, hyM⟩} : Finset M).card ≤ (Finset.univ : Finset M).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hne, Finset.card_univ] at h2
    exact h2
  rcases tree_deg_le_two_iso_path hM_isTree hM_deg_all hM_deg_x with ⟨⟨eM, heM_x⟩⟩
  have heM_y : (eM ⟨y, hyM⟩).val = Fintype.card M - 1 := by
    have hne0 : (eM ⟨y, hyM⟩).val ≠ 0 := by
      intro h0
      have heq : eM ⟨y, hyM⟩ = eM ⟨x, hxM⟩ := by
        rw [heM_x]; exact Fin.ext h0
      exact hxy (congrArg Subtype.val (eM.injective heq)).symm
    have hdeg_img : (pathG (Fintype.card M)).degree (eM ⟨y, hyM⟩) ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard_eq : ((pathG (Fintype.card M)).neighborFinset (eM ⟨y, hyM⟩)).card =
          ((T.induce M).neighborFinset ⟨y, hyM⟩).card := by
        refine Finset.card_bij (fun z _ => eM.symm z) ?_ ?_ ?_
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢
          have := eM.symm.map_rel_iff.mpr hz
          simpa using this
        · intro z1 _ z2 _ h; exact eM.symm.injective h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨eM w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (eM.map_rel_iff.mpr hw), eM.symm_apply_apply w⟩
      rw [hcard_eq, SimpleGraph.card_neighborFinset_eq_degree]
      exact hM_deg_y
    by_contra hne_last
    have hlt : (eM ⟨y, hyM⟩).val + 1 < Fintype.card M := by have := (eM ⟨y, hyM⟩).isLt; omega
    have hpos : 0 < (eM ⟨y, hyM⟩).val := by omega
    have h2 := pathG_degree_inner hpos hlt
    omega
  -- Helper to get path iso on any leg (since neither x nor y belongs to any leg)
  have hleg_iso : ∀ (r u : Fin n) (hru : T.Adj r u)
      (hx_not : x ∉ treeComp hT r u) (hy_not : y ∉ treeComp hT r u),
      Nonempty ({e : T.induce (treeComp hT r u) ≃g pathG (Fintype.card (treeComp hT r u)) //
        e ⟨u, self_mem_treeComp hT hru⟩ =
          ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hru).connected.nonempty⟩}) := by
    intro r u hru hx_not hy_not
    have hT' := treeComp_isTree hT hru
    have hu_nx : u ≠ x := fun h => hx_not (h ▸ self_mem_treeComp hT hru)
    have hu_ny : u ≠ y := fun h => hy_not (h ▸ self_mem_treeComp hT hru)
    have hdu : (T.induce (treeComp hT r u)).degree ⟨u, self_mem_treeComp hT hru⟩ ≤ 1 := by
      rw [← Nat.add_le_add_iff_right (n := 1), treeComp_degree_root hT hru]
      exact hdeg_other u hu_nx hu_ny
    have hdw : ∀ w : treeComp hT r u, (T.induce (treeComp hT r u)).degree w ≤ 2 := by
      intro w
      by_cases hwu : w.1 = u
      · have : w = ⟨u, self_mem_treeComp hT hru⟩ := Subtype.ext hwu; rw [this]; omega
      · rw [treeComp_degree_eq hT hru w hwu]
        exact hdeg_other w.1 (fun h => hx_not (h ▸ w.2)) (fun h => hy_not (h ▸ w.2))
    exact tree_deg_le_two_iso_path hT' hdw hdu
  rcases hleg_iso x w1 hxw1 hxM.1 hyM.1 with ⟨⟨eB, heB⟩⟩
  rcases hleg_iso x w2 hxw2 hxM.2.1 hyM.2.1 with ⟨⟨eC, heC⟩⟩
  rcases hleg_iso y w3 hyw3 hxM.2.2.1 hyM.2.2.1 with ⟨⟨eD, heD⟩⟩
  rcases hleg_iso y w4 hyw4 hxM.2.2.2 hyM.2.2.2 with ⟨⟨eE, heE⟩⟩
  let a := Fintype.card M - 1
  let b := Fintype.card LB
  let c := Fintype.card LC
  let d := Fintype.card LD
  let e := Fintype.card LE
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := Fintype.card_pos_iff.mpr (treeComp_isTree hT hxw1).connected.nonempty
  have hc : 1 ≤ c := Fintype.card_pos_iff.mpr (treeComp_isTree hT hxw2).connected.nonempty
  have hd : 1 ≤ d := Fintype.card_pos_iff.mpr (treeComp_isTree hT hyw3).connected.nonempty
  have he : 1 ≤ e := Fintype.card_pos_iff.mpr (treeComp_isTree hT hyw4).connected.nonempty
  have ha1 : a + 1 = Fintype.card M := by omega
  -- Helper: leg root characterization
  have hleg_root : ∀ (r u : Fin n) (hru : T.Adj r u)
      (el : T.induce (treeComp hT r u) ≃g pathG (Fintype.card (treeComp hT r u)))
      (hel : el ⟨u, self_mem_treeComp hT hru⟩ =
        ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hru).connected.nonempty⟩)
      (z : Fin n) (hz : z ∈ treeComp hT r u),
      (el ⟨z, hz⟩).val = 0 ↔ T.Adj r z := by
    intro r u hru el hel z hz
    constructor
    · intro h0
      have heq : (⟨z, hz⟩ : treeComp hT r u) = ⟨u, self_mem_treeComp hT hru⟩ :=
        el.injective ((Fin.ext h0).trans hel.symm)
      have hzu : z = u := congrArg Subtype.val heq
      subst hzu; exact hru
    · intro hrz
      have hzu : z = u := treeComp_adj_root_eq hT hru hz hrz
      have heq : (⟨z, hz⟩ : treeComp hT r u) = ⟨u, self_mem_treeComp hT hru⟩ := Subtype.ext hzu
      have heq2 : el ⟨z, hz⟩ = ⟨0, Fintype.card_pos_iff.mpr (treeComp_isTree hT hru).connected.nonempty⟩ := by
        rw [heq, hel]
      rw [heq2]
  have hM_root_x : ∀ (z : Fin n) (hz : z ∈ M), (eM ⟨z, hz⟩).val = 0 ↔ z = x := fun z hz => by
    constructor
    · intro h0
      exact congrArg Subtype.val (eM.injective ((Fin.ext h0).trans heM_x.symm))
    · intro hzx; subst hzx; rw [heM_x]
  have hM_root_y : ∀ (z : Fin n) (hz : z ∈ M), (eM ⟨z, hz⟩).val = a ↔ z = y := fun z hz => by
    constructor
    · intro ha0
      exact congrArg Subtype.val (eM.injective (Fin.ext (ha0.trans heM_y.symm)))
    · intro hzy; subst hzy; exact heM_y
  -- Build equivalence Fin n ≃ DS4 a b c d e
  let e_equiv : Fin n ≃ DS4 a b c d e :=
    { toFun := fun v =>
        if hB : v ∈ LB then .legB (eB ⟨v, hB⟩)
        else if hC : v ∈ LC then .legC (eC ⟨v, hC⟩)
        else if hD : v ∈ LD then .legD (eD ⟨v, hD⟩)
        else if hE : v ∈ LE then .legE (eE ⟨v, hE⟩)
        else .mid ⟨(eM ⟨v, ⟨hB, hC, hD, hE⟩⟩).val, by have := (eM ⟨v, ⟨hB, hC, hD, hE⟩⟩).isLt; omega⟩
      invFun := fun
        | .mid p => (eM.symm ⟨p.val, by omega⟩).1
        | .legB i => (eB.symm i).1
        | .legC i => (eC.symm i).1
        | .legD i => (eD.symm i).1
        | .legE i => (eE.symm i).1
      left_inv := fun v => by
        by_cases hB : v ∈ LB
        · simp only [hB, ↓reduceDIte, RelIso.symm_apply_apply]
        · by_cases hC : v ∈ LC
          · simp only [hB, hC, ↓reduceDIte, RelIso.symm_apply_apply]
          · by_cases hD : v ∈ LD
            · simp only [hB, hC, hD, ↓reduceDIte, RelIso.symm_apply_apply]
            · by_cases hE : v ∈ LE
              · simp only [hB, hC, hD, hE, ↓reduceDIte, RelIso.symm_apply_apply]
              · simp only [hB, hC, hD, hE, ↓reduceDIte]
                have hfin : (⟨(eM ⟨v, ⟨hB, hC, hD, hE⟩⟩).val, by have := (eM ⟨v, ⟨hB, hC, hD, hE⟩⟩).isLt; omega⟩ :
                    Fin (Fintype.card M)) = eM ⟨v, ⟨hB, hC, hD, hE⟩⟩ := Fin.ext rfl
                rw [hfin, eM.symm_apply_apply]
      right_inv := fun z => by
        cases z with
        | mid p =>
          have hm := (eM.symm ⟨p.val, by omega⟩).2
          simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ↓reduceDIte, DS4.mid.injEq]
          have hsub : (⟨(eM.symm ⟨p.val, by omega⟩).1, hm⟩ : M) = eM.symm ⟨p.val, by omega⟩ := Subtype.ext rfl
          have hv : (eM ⟨(eM.symm ⟨p.val, by omega⟩).1, hm⟩).val = p.val := by rw [hsub, eM.apply_symm_apply]
          exact Fin.ext hv
        | legB i =>
          have hB : (eB.symm i).1 ∈ LB := (eB.symm i).2
          simp only [hB, ↓reduceDIte, DS4.legB.injEq]
          have hsub : (⟨(eB.symm i).1, hB⟩ : LB) = eB.symm i := Subtype.ext rfl
          rw [hsub]; exact eB.apply_symm_apply i
        | legC i =>
          have hC : (eC.symm i).1 ∈ LC := (eC.symm i).2
          have hB : (eC.symm i).1 ∉ LB := fun h => hdisj_BC h hC
          simp only [hB, hC, ↓reduceDIte, DS4.legC.injEq]
          have hsub : (⟨(eC.symm i).1, hC⟩ : LC) = eC.symm i := Subtype.ext rfl
          rw [hsub]; exact eC.apply_symm_apply i
        | legD i =>
          have hD : (eD.symm i).1 ∈ LD := (eD.symm i).2
          have hB : (eD.symm i).1 ∉ LB := fun h => hdisj_BD h hD
          have hC : (eD.symm i).1 ∉ LC := fun h => hdisj_CD h hD
          simp only [hB, hC, hD, ↓reduceDIte, DS4.legD.injEq]
          have hsub : (⟨(eD.symm i).1, hD⟩ : LD) = eD.symm i := Subtype.ext rfl
          rw [hsub]; exact eD.apply_symm_apply i
        | legE i =>
          have hE : (eE.symm i).1 ∈ LE := (eE.symm i).2
          have hB : (eE.symm i).1 ∉ LB := fun h => hdisj_BE h hE
          have hC : (eE.symm i).1 ∉ LC := fun h => hdisj_CE h hE
          have hD : (eE.symm i).1 ∉ LD := fun h => hdisj_DE h hE
          simp only [hB, hC, hD, hE, ↓reduceDIte, DS4.legE.injEq]
          have hsub : (⟨(eE.symm i).1, hE⟩ : LE) = eE.symm i := Subtype.ext rfl
          rw [hsub]; exact eE.apply_symm_apply i }
  -- Helper: adjacency between M and legs
  have hM_adj_B : ∀ {u v : Fin n} (hu : u ∈ M) (hv : v ∈ LB),
      ((eM ⟨u, hu⟩).val = 0 ∧ (eB ⟨v, hv⟩).val = 0) ↔ T.Adj u v := fun {u v} hu hv => by
    rw [hM_root_x _ hu, hleg_root x w1 hxw1 eB heB _ hv]
    constructor
    · rintro ⟨rfl, h⟩; exact h
    · intro huv
      have hux : u = x := by
        by_contra hne
        exact treeComp_no_cross_edge hT hxux hxw1 hw1_ne.symm (hM_ux hu hne) hv huv
      subst u; exact ⟨rfl, huv⟩
  have hM_adj_C : ∀ {u v : Fin n} (hu : u ∈ M) (hv : v ∈ LC),
      ((eM ⟨u, hu⟩).val = 0 ∧ (eC ⟨v, hv⟩).val = 0) ↔ T.Adj u v := fun {u v} hu hv => by
    rw [hM_root_x _ hu, hleg_root x w2 hxw2 eC heC _ hv]
    constructor
    · rintro ⟨rfl, h⟩; exact h
    · intro huv
      have hux : u = x := by
        by_contra hne
        exact treeComp_no_cross_edge hT hxux hxw2 hw2_ne.symm (hM_ux hu hne) hv huv
      subst u; exact ⟨rfl, huv⟩
  have hM_adj_D : ∀ {u v : Fin n} (hu : u ∈ M) (hv : v ∈ LD),
      ((eM ⟨u, hu⟩).val = a ∧ (eD ⟨v, hv⟩).val = 0) ↔ T.Adj u v := fun {u v} hu hv => by
    rw [hM_root_y _ hu, hleg_root y w3 hyw3 eD heD _ hv]
    constructor
    · rintro ⟨rfl, h⟩; exact h
    · intro huv
      have huy : u = y := by
        by_contra hne
        exact treeComp_no_cross_edge hT hyuy hyw3 hw3_ne.symm (hM_uy hu hne) hv huv
      subst u; exact ⟨rfl, huv⟩
  have hM_adj_E : ∀ {u v : Fin n} (hu : u ∈ M) (hv : v ∈ LE),
      ((eM ⟨u, hu⟩).val = a ∧ (eE ⟨v, hv⟩).val = 0) ↔ T.Adj u v := fun {u v} hu hv => by
    rw [hM_root_y _ hu, hleg_root y w4 hyw4 eE heE _ hv]
    constructor
    · rintro ⟨rfl, h⟩; exact h
    · intro huv
      have huy : u = y := by
        by_contra hne
        exact treeComp_no_cross_edge hT hyuy hyw4 hw4_ne.symm (hM_uy hu hne) hv huv
      subst u; exact ⟨rfl, huv⟩
  let iso : T ≃g doubleStar4 a b c d e :=
    { toEquiv := e_equiv
      map_rel_iff' := by
        intro u v
        dsimp only [e_equiv, Equiv.coe_fn_mk]
        by_cases huB : u ∈ LB
        · by_cases hvB : v ∈ LB
          · simp only [huB, hvB, ↓reduceDIte]
            simpa [doubleStar4, ds4Adj, pathG, SimpleGraph.pathGraph_adj] using
              eB.map_rel_iff (a := ⟨u, huB⟩) (b := ⟨v, hvB⟩)
          · by_cases hvC : v ∈ LC
            · simp only [huB, hvB, hvC, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
              exact treeComp_no_cross_edge hT hxw1 hxw2 hw12 huB hvC
            · by_cases hvD : v ∈ LD
              · simp only [huB, hvB, hvC, hvD, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                exact treeComp_no_cross_edge hT hyuy hyw3 hw3_ne.symm (hLB_sub huB) hvD
              · by_cases hvE : v ∈ LE
                · simp only [huB, hvB, hvC, hvD, hvE, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                  exact treeComp_no_cross_edge hT hyuy hyw4 hw4_ne.symm (hLB_sub huB) hvE
                · simp only [huB, hvB, hvC, hvD, hvE, ↓reduceDIte]
                  change ((eM ⟨v, ⟨hvB, hvC, hvD, hvE⟩⟩).val = 0 ∧ (eB ⟨u, huB⟩).val = 0) ↔ T.Adj u v
                  rw [hM_adj_B ⟨hvB, hvC, hvD, hvE⟩ huB]
                  exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
        · by_cases huC : u ∈ LC
          · by_cases hvB : v ∈ LB
            · simp only [huB, huC, hvB, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
              exact treeComp_no_cross_edge hT hxw2 hxw1 hw12.symm huC hvB
            · by_cases hvC : v ∈ LC
              · simp only [huB, huC, hvB, hvC, ↓reduceDIte]
                simpa [doubleStar4, ds4Adj, pathG, SimpleGraph.pathGraph_adj] using
                  eC.map_rel_iff (a := ⟨u, huC⟩) (b := ⟨v, hvC⟩)
              · by_cases hvD : v ∈ LD
                · simp only [huB, huC, hvB, hvC, hvD, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                  exact treeComp_no_cross_edge hT hyuy hyw3 hw3_ne.symm (hLC_sub huC) hvD
                · by_cases hvE : v ∈ LE
                  · simp only [huB, huC, hvB, hvC, hvD, hvE, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                    exact treeComp_no_cross_edge hT hyuy hyw4 hw4_ne.symm (hLC_sub huC) hvE
                  · simp only [huB, huC, hvB, hvC, hvD, hvE, ↓reduceDIte]
                    change ((eM ⟨v, ⟨hvB, hvC, hvD, hvE⟩⟩).val = 0 ∧ (eC ⟨u, huC⟩).val = 0) ↔ T.Adj u v
                    rw [hM_adj_C ⟨hvB, hvC, hvD, hvE⟩ huC]
                    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
          · by_cases huD : u ∈ LD
            · by_cases hvB : v ∈ LB
              · simp only [huB, huC, huD, hvB, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                exact treeComp_no_cross_edge hT hyw3 hyuy hw3_ne huD (hLB_sub hvB)
              · by_cases hvC : v ∈ LC
                · simp only [huB, huC, huD, hvB, hvC, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                  exact treeComp_no_cross_edge hT hyw3 hyuy hw3_ne huD (hLC_sub hvC)
                · by_cases hvD : v ∈ LD
                  · simp only [huB, huC, huD, hvB, hvC, hvD, ↓reduceDIte]
                    simpa [doubleStar4, ds4Adj, pathG, SimpleGraph.pathGraph_adj] using
                      eD.map_rel_iff (a := ⟨u, huD⟩) (b := ⟨v, hvD⟩)
                  · by_cases hvE : v ∈ LE
                    · simp only [huB, huC, huD, hvB, hvC, hvD, hvE, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                      exact treeComp_no_cross_edge hT hyw3 hyw4 hw34 huD hvE
                    · simp only [huB, huC, huD, hvB, hvC, hvD, hvE, ↓reduceDIte]
                      change ((eM ⟨v, ⟨hvB, hvC, hvD, hvE⟩⟩).val = a ∧ (eD ⟨u, huD⟩).val = 0) ↔ T.Adj u v
                      rw [hM_adj_D ⟨hvB, hvC, hvD, hvE⟩ huD]
                      exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
            · by_cases huE : u ∈ LE
              · by_cases hvB : v ∈ LB
                · simp only [huB, huC, huD, huE, hvB, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                  exact treeComp_no_cross_edge hT hyw4 hyuy hw4_ne huE (hLB_sub hvB)
                · by_cases hvC : v ∈ LC
                  · simp only [huB, huC, huD, huE, hvB, hvC, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                    exact treeComp_no_cross_edge hT hyw4 hyuy hw4_ne huE (hLC_sub hvC)
                  · by_cases hvD : v ∈ LD
                    · simp only [huB, huC, huD, huE, hvB, hvC, hvD, ↓reduceDIte, doubleStar4, ds4Adj, false_iff]
                      exact treeComp_no_cross_edge hT hyw4 hyw3 hw34.symm huE hvD
                    · by_cases hvE : v ∈ LE
                      · simp only [huB, huC, huD, huE, hvB, hvC, hvD, hvE, ↓reduceDIte]
                        simpa [doubleStar4, ds4Adj, pathG, SimpleGraph.pathGraph_adj] using
                          eE.map_rel_iff (a := ⟨u, huE⟩) (b := ⟨v, hvE⟩)
                      · simp only [huB, huC, huD, huE, hvB, hvC, hvD, hvE, ↓reduceDIte]
                        change ((eM ⟨v, ⟨hvB, hvC, hvD, hvE⟩⟩).val = a ∧ (eE ⟨u, huE⟩).val = 0) ↔ T.Adj u v
                        rw [hM_adj_E ⟨hvB, hvC, hvD, hvE⟩ huE]
                        exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
              · by_cases hvB : v ∈ LB
                · simp only [huB, huC, huD, huE, hvB, ↓reduceDIte]
                  change ((eM ⟨u, ⟨huB, huC, huD, huE⟩⟩).val = 0 ∧ (eB ⟨v, hvB⟩).val = 0) ↔ T.Adj u v
                  exact hM_adj_B ⟨huB, huC, huD, huE⟩ hvB
                · by_cases hvC : v ∈ LC
                  · simp only [huB, huC, huD, huE, hvB, hvC, ↓reduceDIte]
                    change ((eM ⟨u, ⟨huB, huC, huD, huE⟩⟩).val = 0 ∧ (eC ⟨v, hvC⟩).val = 0) ↔ T.Adj u v
                    exact hM_adj_C ⟨huB, huC, huD, huE⟩ hvC
                  · by_cases hvD : v ∈ LD
                    · simp only [huB, huC, huD, huE, hvB, hvC, hvD, ↓reduceDIte]
                      change ((eM ⟨u, ⟨huB, huC, huD, huE⟩⟩).val = a ∧ (eD ⟨v, hvD⟩).val = 0) ↔ T.Adj u v
                      exact hM_adj_D ⟨huB, huC, huD, huE⟩ hvD
                    · by_cases hvE : v ∈ LE
                      · simp only [huB, huC, huD, huE, hvB, hvC, hvD, hvE, ↓reduceDIte]
                        change ((eM ⟨u, ⟨huB, huC, huD, huE⟩⟩).val = a ∧ (eE ⟨v, hvE⟩).val = 0) ↔ T.Adj u v
                        exact hM_adj_E ⟨huB, huC, huD, huE⟩ hvE
                      · simp only [huB, huC, huD, huE, hvB, hvC, hvD, hvE, ↓reduceDIte]
                        have hiff := eM.map_rel_iff (a := ⟨u, ⟨huB, huC, huD, huE⟩⟩) (b := ⟨v, ⟨hvB, hvC, hvD, hvE⟩⟩)
                        simpa [doubleStar4, ds4Adj, pathG, SimpleGraph.pathGraph_adj] using hiff }
  have hcard_eq : a + 1 + b + c + d + e = n := by
    have h1 := Fintype.card_congr iso.toEquiv
    rw [Fintype.card_fin, card_ds4] at h1
    omega
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, hcard_eq, ⟨iso⟩⟩

-- RTree.homVec is invariant under graph isomorphisms
lemma RTree.homVec_iso {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    {G₁ : SimpleGraph β₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph β₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (t : RTree) (x : β₁) :
    t.homVec G₁ x = t.homVec G₂ (e x) := by
  suffices hgen : ∀ k : ℕ, ∀ u : RTree, u.size ≤ k → ∀ z : β₁, u.homVec G₁ z = u.homVec G₂ (e z) from
    hgen t.size t le_rfl x
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu z
    cases u with
    | node cs =>
      have hsz_lt : ∀ c ∈ cs, c.size < k := fun c hc => by
        have hmem : c.size ≤ (cs.map RTree.size).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simp only [RTree.size] at hu; omega
      rw [RTree.homVec_node, RTree.homVec_node]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact e.map_rel_iff.mpr hy
      · intro y1 _ y2 _ h; exact e.injective h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have := e.symm.map_rel_iff.mpr hw; simpa using this), e.apply_symm_apply w⟩
      · intro y _; exact ih c.size (hsz_lt c hc) c le_rfl y

-- Explicit degree evaluations on doubleStar4 a b c d e (for a ≥ 1 and b, c, d, e ∈ {1, 2})
lemma ds4_neighborFinset_mid_zero {a b c d e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (doubleStar4 a b c d e).neighborFinset (.mid ⟨0, Nat.succ_pos a⟩) =
      {.mid ⟨1, by omega⟩, .legB ⟨0, hb⟩, .legC ⟨0, hc⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false]; omega
  | legB j => simp only [doubleStar4, ds4Adj, DS4.legB.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, false_or, true_and]
  | legC i => simp only [doubleStar4, ds4Adj, DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or, true_and]
  | legD _ => simp only [doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legE _ => simp only [doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega

lemma ds4_neighborFinset_mid_last {a b c d e : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (doubleStar4 a b c d e).neighborFinset (.mid ⟨a, Nat.lt_succ_self a⟩) =
      {.mid ⟨a - 1, by omega⟩, .legD ⟨0, hd⟩, .legE ⟨0, he⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q =>
    have := q.isLt
    simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false]; omega
  | legB _ => simp only [doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legC _ => simp only [doubleStar4, ds4Adj, Fin.val_mk, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legD i => simp only [doubleStar4, ds4Adj, DS4.legD.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, false_or, true_and]
  | legE i => simp only [doubleStar4, ds4Adj, DS4.legE.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or, true_and]

lemma ds4_neighborFinset_mid_inner {a b c d e : ℕ} {p : Fin (a + 1)} (hp0 : 0 < p.val) (hpa : p.val < a) :
    (doubleStar4 a b c d e).neighborFinset (.mid p) =
      {.mid ⟨p.val - 1, by omega⟩, .mid ⟨p.val + 1, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk]; omega
  | legB _ => simp only [doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legC _ => simp only [doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legD _ => simp only [doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega
  | legE _ => simp only [doubleStar4, ds4Adj, reduceCtorEq, or_false, iff_false, not_and]; omega

lemma ds4_neighborFinset_legB_one {a b c d e : ℕ} (hb : b = 1) :
    (doubleStar4 a b c d e).neighborFinset (.legB ⟨0, by omega⟩) = {.mid ⟨0, Nat.succ_pos a⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
  | legB l =>
    have := l.isLt; simp only [reduceCtorEq, iff_false]
    change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legB_two_zero {a b c d e : ℕ} (hb : b = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legB ⟨0, by omega⟩) =
      {.mid ⟨0, Nat.succ_pos a⟩, .legB ⟨1, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
  | legB l =>
    have := l.isLt; simp only [DS4.legB.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
    change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legB_two_one {a b c d e : ℕ} (hb : b = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legB ⟨1, by omega⟩) = {.legB ⟨0, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | legB l =>
    have := l.isLt; simp only [DS4.legB.injEq, Fin.ext_iff, Fin.val_mk]
    change (1 + 1 = l.val ∨ l.val + 1 = 1) ↔ l.val = 0; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legC_one {a b c d e : ℕ} (hc : c = 1) :
    (doubleStar4 a b c d e).neighborFinset (.legC ⟨0, by omega⟩) = {.mid ⟨0, Nat.succ_pos a⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
  | legC l =>
    have := l.isLt; simp only [reduceCtorEq, iff_false]
    change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legC_two_zero {a b c d e : ℕ} (hc : c = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legC ⟨0, by omega⟩) =
      {.mid ⟨0, Nat.succ_pos a⟩, .legC ⟨1, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
  | legC l =>
    have := l.isLt; simp only [DS4.legC.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
    change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legC_two_one {a b c d e : ℕ} (hc : c = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legC ⟨1, by omega⟩) = {.legC ⟨0, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | legC l =>
    have := l.isLt; simp only [DS4.legC.injEq, Fin.ext_iff, Fin.val_mk]
    change (1 + 1 = l.val ∨ l.val + 1 = 1) ↔ l.val = 0; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legD_one {a b c d e : ℕ} (hd : d = 1) :
    (doubleStar4 a b c d e).neighborFinset (.legD ⟨0, by omega⟩) = {.mid ⟨a, Nat.lt_succ_self a⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
  | legD l =>
    have := l.isLt; simp only [reduceCtorEq, iff_false]
    change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legD_two_zero {a b c d e : ℕ} (hd : d = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legD ⟨0, by omega⟩) =
      {.mid ⟨a, Nat.lt_succ_self a⟩, .legD ⟨1, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
  | legD l =>
    have := l.isLt; simp only [DS4.legD.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
    change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legD_two_one {a b c d e : ℕ} (hd : d = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legD ⟨1, by omega⟩) = {.legD ⟨0, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | legD l =>
    have := l.isLt; simp only [DS4.legD.injEq, Fin.ext_iff, Fin.val_mk]
    change (1 + 1 = l.val ∨ l.val + 1 = 1) ↔ l.val = 0; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legE_one {a b c d e : ℕ} (he : e = 1) :
    (doubleStar4 a b c d e).neighborFinset (.legE ⟨0, by omega⟩) = {.mid ⟨a, Nat.lt_succ_self a⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, and_true]
  | legE l =>
    have := l.isLt; simp only [reduceCtorEq, iff_false]
    change ¬ (0 + 1 = l.val ∨ l.val + 1 = 0); omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legE_two_zero {a b c d e : ℕ} (he : e = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legE ⟨0, by omega⟩) =
      {.mid ⟨a, Nat.lt_succ_self a⟩, .legE ⟨1, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | mid q => simp only [doubleStar4, ds4Adj, DS4.mid.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, or_false, and_true]
  | legE l =>
    have := l.isLt; simp only [DS4.legE.injEq, Fin.ext_iff, Fin.val_mk, reduceCtorEq, false_or]
    change (0 + 1 = l.val ∨ l.val + 1 = 0) ↔ l.val = 1; omega
  | _ => simp [doubleStar4, ds4Adj]

lemma ds4_neighborFinset_legE_two_one {a b c d e : ℕ} (he : e = 2) :
    (doubleStar4 a b c d e).neighborFinset (.legE ⟨1, by omega⟩) = {.legE ⟨0, by omega⟩} := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases w with
  | legE l =>
    have := l.isLt; simp only [DS4.legE.injEq, Fin.ext_iff, Fin.val_mk]
    change (1 + 1 = l.val ∨ l.val + 1 = 1) ↔ l.val = 0; omega
  | _ => simp [doubleStar4, ds4Adj]

-- Lemma weak-4leaves2: doubleStar4 a 2 2 2 2 satisfies (a + 8) * 2^(m - 1) ≤ hom H G
lemma hom_ds4_all_two_ge {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree) :
    (a + 8) * 2 ^ (m - 1) ≤ hom H (doubleStar4 a 2 2 2 2) := by
  classical
  let G := doubleStar4 a 2 2 2 2
  have hdeg_mid0 : G.degree (.mid ⟨0, Nat.succ_pos a⟩) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_zero ha (by decide) (by decide)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg_mida : G.degree (.mid ⟨a, Nat.lt_succ_self a⟩) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_last ha (by decide) (by decide)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg_mid_in : ∀ p : Fin (a + 1), 0 < p.val → p.val < a → G.degree (.mid p) = 2 := by
    intro p hp0 hpa
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_inner hp0 hpa]
    rw [Finset.card_pair]
    intro h; have := congrArg (fun x => match x with | .mid q => q.val | _ => 0) h; dsimp at this; omega
  have hdeg_B0 : G.degree (.legB ⟨0, by decide⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legB_two_zero rfl, Finset.card_pair (by simp)]
  have hdeg_B1 : G.degree (.legB ⟨1, by decide⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legB_two_one rfl, Finset.card_singleton]
  have hdeg_C0 : G.degree (.legC ⟨0, by decide⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legC_two_zero rfl, Finset.card_pair (by simp)]
  have hdeg_C1 : G.degree (.legC ⟨1, by decide⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legC_two_one rfl, Finset.card_singleton]
  have hdeg_D0 : G.degree (.legD ⟨0, by decide⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legD_two_zero rfl, Finset.card_pair (by simp)]
  have hdeg_D1 : G.degree (.legD ⟨1, by decide⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legD_two_one rfl, Finset.card_singleton]
  have hdeg_E0 : G.degree (.legE ⟨0, by decide⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legE_two_zero rfl, Finset.card_pair (by simp)]
  have hdeg_E1 : G.degree (.legE ⟨1, by decide⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legE_two_one rfl, Finset.card_singleton]
  -- Key weighted degree identity for ANY f : DS4 a 2 2 2 2 → ℕ
  have hdeg_sum_id : ∀ f : DS4 a 2 2 2 2 → ℕ,
      (∑ y : DS4 a 2 2 2 2, G.degree y * f y) +
        f (.legB ⟨1, by decide⟩) + f (.legC ⟨1, by decide⟩) +
        f (.legD ⟨1, by decide⟩) + f (.legE ⟨1, by decide⟩) =
      2 * (∑ y : DS4 a 2 2 2 2, f y) +
        f (.mid ⟨0, Nat.succ_pos a⟩) + f (.mid ⟨a, Nat.lt_succ_self a⟩) := by
    intro f
    have hsplit : ∀ g : DS4 a 2 2 2 2 → ℕ,
        ∑ y : DS4 a 2 2 2 2, g y =
          (∑ p : Fin (a + 1), g (.mid p)) +
          (g (.legB ⟨0, by decide⟩) + g (.legB ⟨1, by decide⟩)) +
          (g (.legC ⟨0, by decide⟩) + g (.legC ⟨1, by decide⟩)) +
          (g (.legD ⟨0, by decide⟩) + g (.legD ⟨1, by decide⟩)) +
          (g (.legE ⟨0, by decide⟩) + g (.legE ⟨1, by decide⟩)) := by
      intro g
      rw [← Fintype.sum_equiv (ds4EquivSum a 2 2 2 2).symm _ _ (fun _ => rfl)]
      simp only [Fintype.sum_sum_type, ds4EquivSum, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
      change (∑ p : Fin (a + 1), g (.mid p)) +
          ((g (.legB ⟨0, by decide⟩) + g (.legB ⟨1, by decide⟩)) +
           ((g (.legC ⟨0, by decide⟩) + g (.legC ⟨1, by decide⟩)) +
            ((g (.legD ⟨0, by decide⟩) + g (.legD ⟨1, by decide⟩)) +
             (g (.legE ⟨0, by decide⟩) + g (.legE ⟨1, by decide⟩))))) = _
      ring
    rw [hsplit (fun y => G.degree y * f y), hsplit f,
      hdeg_B0, hdeg_B1, hdeg_C0, hdeg_C1, hdeg_D0, hdeg_D1, hdeg_E0, hdeg_E1]
    have hmid_eq : (∑ p : Fin (a + 1), G.degree (.mid p) * f (.mid p)) =
        2 * (∑ p : Fin (a + 1), f (.mid p)) +
          f (.mid ⟨0, Nat.succ_pos a⟩) + f (.mid ⟨a, Nat.lt_succ_self a⟩) := by
      let p0 : Fin (a + 1) := ⟨0, Nat.succ_pos a⟩
      let pa : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      have hne : pa ≠ p0 := fun h => by have := congrArg Fin.val h; simp [p0, pa] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩)]
      rw [← Finset.add_sum_erase _ (fun p => f (.mid p)) (Finset.mem_univ p0),
        ← Finset.add_sum_erase _ (fun p => f (.mid p)) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩)]
      have hmid_in : ∑ p ∈ (Finset.univ.erase p0).erase pa, G.degree (.mid p) * f (.mid p) =
          2 * ∑ p ∈ (Finset.univ.erase p0).erase pa, f (.mid p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_a : p.val ≠ a := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
        have hp_0 : p.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Fin.ext h)
        have := p.isLt
        rw [hdeg_mid_in p (by omega) (by omega)]
      rw [hmid_in, hdeg_mid0, hdeg_mida]; ring
    rw [hmid_eq]; ring
  -- Symmetry + 2x bound for any nontrivial RTree
  have hrtree_ineq : ∀ t : RTree, 2 ≤ t.size →
      t.homVec G (.legB ⟨1, by decide⟩) + t.homVec G (.legC ⟨1, by decide⟩) ≤
        t.homVec G (.mid ⟨0, Nat.succ_pos a⟩) ∧
      t.homVec G (.legD ⟨1, by decide⟩) + t.homVec G (.legE ⟨1, by decide⟩) ≤
        t.homVec G (.mid ⟨a, Nat.lt_succ_self a⟩) := by
    intro t ht
    have hBC : t.homVec G (.legC ⟨1, by decide⟩) = t.homVec G (.legB ⟨1, by decide⟩) :=
      (RTree.homVec_iso (ds4_swap_bc a 2 2 2 2) t (.legB ⟨1, by decide⟩)).symm
    have hDB : t.homVec G (.legD ⟨1, by decide⟩) = t.homVec G (.legB ⟨1, by decide⟩) :=
      (RTree.homVec_iso (ds4_flip a 2 2 2 2) t (.legB ⟨1, by decide⟩)).symm
    have hEB : t.homVec G (.legE ⟨1, by decide⟩) = t.homVec G (.legB ⟨1, by decide⟩) := by
      have h := (RTree.homVec_iso ((ds4_swap_bc a 2 2 2 2).trans (ds4_flip a 2 2 2 2)) t (.legB ⟨1, by decide⟩)).symm
      simpa [ds4_flip, ds4_swap_bc, ds4FlipFun, ds4SwapFun] using h
    have hmida : t.homVec G (.mid ⟨a, Nat.lt_succ_self a⟩) = t.homVec G (.mid ⟨0, Nat.succ_pos a⟩) := by
      have h := (RTree.homVec_iso (ds4_flip a 2 2 2 2) t (.mid ⟨0, Nat.succ_pos a⟩)).symm
      have heq : (ds4_flip a 2 2 2 2) (.mid ⟨0, Nat.succ_pos a⟩) = .mid ⟨a, Nat.lt_succ_self a⟩ := by
        simp only [ds4_flip, ds4FlipFun, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Nat.sub_zero]
      rwa [heq] at h
    suffices h2le : 2 * t.homVec G (.legB ⟨1, by decide⟩) ≤ t.homVec G (.mid ⟨0, Nat.succ_pos a⟩) by
      omega
    cases t with
    | node cs =>
      cases cs with
      | nil => simp [RTree.size] at ht
      | cons c0 cs' =>
        have hstep : ∀ c : RTree,
            2 * (∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c.homVec G y) ≤
              ∑ y ∈ G.neighborFinset (.mid ⟨0, Nat.succ_pos a⟩), c.homVec G y := by
          intro c
          rw [ds4_neighborFinset_legB_two_one rfl, Finset.sum_singleton,
            ds4_neighborFinset_mid_zero ha (by decide) (by decide),
            Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          have hc_eq : c.homVec G (.legC ⟨0, by decide⟩) = c.homVec G (.legB ⟨0, by decide⟩) :=
            (RTree.homVec_iso (ds4_swap_bc a 2 2 2 2) c (.legB ⟨0, by decide⟩)).symm
          omega
        rw [RTree.homVec_node, RTree.homVec_node, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        have hrest : (cs'.map fun c => ∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c.homVec G y).prod ≤
            (cs'.map fun c => ∑ y ∈ G.neighborFinset (.mid ⟨0, Nat.succ_pos a⟩), c.homVec G y).prod := by
          clear ht c0 hBC hDB hEB hmida
          induction cs' with
          | nil => simp
          | cons c l ih =>
            simp only [List.map_cons, List.prod_cons]
            exact Nat.mul_le_mul (by have := hstep c; omega) ih
        have h0 := hstep c0
        calc 2 * ((∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c0.homVec G y) *
                (cs'.map fun c => ∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c.homVec G y).prod)
            = (2 * ∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c0.homVec G y) *
                (cs'.map fun c => ∑ y ∈ G.neighborFinset (.legB ⟨1, by decide⟩), c.homVec G y).prod := by ring
          _ ≤ (∑ y ∈ G.neighborFinset (.mid ⟨0, Nat.succ_pos a⟩), c0.homVec G y) *
                (cs'.map fun c => ∑ y ∈ G.neighborFinset (.mid ⟨0, Nat.succ_pos a⟩), c.homVec G y).prod :=
              Nat.mul_le_mul h0 hrest
  -- Induct on k ≥ 2 over arbitrary finite vertex type γ
  suffices hgen : ∀ k : ℕ, 2 ≤ k →
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (H' : SimpleGraph γ) [DecidableRel H'.Adj],
        H'.IsTree → Fintype.card γ = k → (a + 8) * 2 ^ (k - 1) ≤ hom H' G from
    hgen m hm H hH (Fintype.card_fin m)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro γ _ _ H' _ hH' hcard
    by_cases hk1 : k = 1
    · subst hk1
      -- 2-vertex tree: hom H' G = ∑ y, G.degree y = 2 * (a + 8)
      rcases hH'.connected.nonempty with ⟨r⟩
      have hr_deg1 : H'.degree r = 1 := by
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H'
        have hedge := hH'.card_edgeFinset
        rw [hcard] at hedge
        have hpos : ∀ v : γ, 1 ≤ H'.degree v := fun v => by
          have hne : ∃ w : γ, w ≠ v := by
            by_contra hall; push Not at hall
            have : Fintype.card γ ≤ 1 := by
              have hsub : (Finset.univ : Finset γ) ⊆ {v} := fun w _ => Finset.mem_singleton.mpr (hall w)
              simpa using Finset.card_le_card hsub
            omega
          rcases hne with ⟨w, hw⟩
          cases hp : treePath hH' v w with
          | nil => exact absurd rfl hw.symm
          | @cons _ u _ hvu _ =>
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H' v u).mpr hvu⟩
        have hsum_er := Finset.add_sum_erase Finset.univ (fun v => H'.degree v) (Finset.mem_univ r)
        have hcard_er : (Finset.univ.erase r).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]
        rcases Finset.card_eq_one.mp hcard_er with ⟨u, hu⟩
        rw [hu, Finset.sum_singleton] at hsum_er
        have := hpos r; have := hpos u; omega
      have hcard_n : (H'.neighborFinset r).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard_n with ⟨u, hu_set⟩
      have hru : H'.Adj r u := (SimpleGraph.mem_neighborFinset H' r u).mp (by rw [hu_set]; simp)
      have hhom2 : hom H' G = ∑ y : DS4 a 2 2 2 2, G.degree y := by
        rw [hom_eq_sum_homRoot H' r G]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hattach : (H'.neighborFinset r).attach = {⟨u, by rw [hu_set]; simp⟩} := by
          ext ⟨w, hw⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          rw [hu_set, Finset.mem_singleton] at hw; exact hw
        rw [homRoot_tree_step hH' r G y, hattach, Finset.prod_singleton]
        have hcard_u : Fintype.card (treeComp hH' r u) = 1 := by
          have h := sum_card_treeComp hH' r
          rw [hu_set, Finset.sum_singleton, hcard] at h; omega
        have hone : ∀ z : DS4 a 2 2 2 2, homRoot (H'.induce (treeComp hH' r u))
            ⟨u, self_mem_treeComp hH' hru⟩ G z = 1 := fun z => by
          rcases exists_rtree_of_isTree 1 _ (treeComp_isTree hH' hru) hcard_u ⟨u, self_mem_treeComp hH' hru⟩ with ⟨t1, ht1, _, hv1⟩
          rw [← hv1 G z]
          cases t1 with
          | node cs =>
            cases cs with
            | nil => rw [RTree.homVec_node]; simp
            | cons c _ => have := c.size_pos; rw [hcard_u] at ht1; simp [RTree.size] at ht1; omega
        simp only [hone, Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
      rw [hhom2]
      have hsum1 := hdeg_sum_id (fun _ => 1)
      have hcardG : (∑ _y : DS4 a 2 2 2 2, (1 : ℕ)) = a + 9 := by
        simp only [Finset.sum_const, Finset.card_univ, card_ds4, smul_eq_mul, mul_one]
      simp only [mul_one, hcardG] at hsum1
      omega
    · have hk2 : 2 ≤ k := by omega
      -- H' has k + 1 ≥ 3 vertices, so H' has a leaf v with unique neighbor u
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H'
      have hedge := hH'.card_edgeFinset
      rw [hcard] at hedge
      have hex_leaf : ∃ v : γ, H'.degree v = 1 := by
        by_contra h
        push Not at h
        have hpos : ∀ v : γ, 1 ≤ H'.degree v := fun v => by
          have hne : ∃ w : γ, w ≠ v := by
            by_contra hall; push Not at hall
            have : Fintype.card γ ≤ 1 := by
              have hsub : (Finset.univ : Finset γ) ⊆ {v} := fun w _ => Finset.mem_singleton.mpr (hall w)
              simpa using Finset.card_le_card hsub
            omega
          rcases hne with ⟨w, hw⟩
          cases hp : treePath hH' v w with
          | nil => exact absurd rfl hw.symm
          | @cons _ u _ hvu _ =>
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H' v u).mpr hvu⟩
        have hge2 : 2 * (k + 1) ≤ ∑ v : γ, H'.degree v := by
          calc 2 * (k + 1) = ∑ _v : γ, 2 := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
            _ ≤ ∑ v : γ, H'.degree v := Finset.sum_le_sum fun v _ => by have := hpos v; have := h v; omega
        omega
      rcases hex_leaf with ⟨v, hv1⟩
      have hcard_n : (H'.neighborFinset v).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard_n with ⟨u, hu_set⟩
      have hvu : H'.Adj v u := (SimpleGraph.mem_neighborFinset H' v u).mp (by rw [hu_set]; simp)
      let Hsub := H'.induce (treeComp hH' v u)
      have hHsub : Hsub.IsTree := treeComp_isTree hH' hvu
      have hcard_sub : Fintype.card (treeComp hH' v u) = k := by
        have h := sum_card_treeComp hH' v
        rw [hu_set, Finset.sum_singleton, hcard] at h; omega
      rcases exists_rtree_of_isTree k Hsub hHsub hcard_sub ⟨u, self_mem_treeComp hH' hvu⟩ with ⟨t, ht_sz, _, ht_hv⟩
      have hhom_sub : hom Hsub G = ∑ y : DS4 a 2 2 2 2, t.homVec G y := by
        rw [hom_eq_sum_homRoot Hsub ⟨u, self_mem_treeComp hH' hvu⟩ G]
        exact Finset.sum_congr rfl fun y _ => (ht_hv G y).symm
      have hhom_H' : hom H' G = ∑ y : DS4 a 2 2 2 2, G.degree y * t.homVec G y := by
        rw [hom_eq_sum_homRoot H' v G]
        have hstep : ∀ x : DS4 a 2 2 2 2,
            homRoot H' v G x = ∑ y ∈ G.neighborFinset x, t.homVec G y := fun x => by
          have hattach : (H'.neighborFinset v).attach = {⟨u, by rw [hu_set]; simp⟩} := by
            ext ⟨w, hw⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
            rw [hu_set, Finset.mem_singleton] at hw; exact hw
          rw [homRoot_tree_step hH' v G x, hattach, Finset.prod_singleton]
          exact Finset.sum_congr rfl fun y _ => (ht_hv G y).symm
        simp_rw [hstep]
        calc (∑ x : DS4 a 2 2 2 2, ∑ y ∈ G.neighborFinset x, t.homVec G y)
            = ∑ x : DS4 a 2 2 2 2, ∑ y : DS4 a 2 2 2 2, if G.Adj x y then t.homVec G y else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter]
              congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
          _ = ∑ y : DS4 a 2 2 2 2, ∑ x : DS4 a 2 2 2 2, if G.Adj x y then t.homVec G y else 0 := Finset.sum_comm
          _ = ∑ y : DS4 a 2 2 2 2, G.degree y * t.homVec G y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 1
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      have h2ge : 2 * hom Hsub G ≤ hom H' G := by
        rw [hhom_sub, hhom_H']
        have hsum_id := hdeg_sum_id (t.homVec G)
        have hineq := hrtree_ineq t (by omega)
        omega
      have hih := ih hk2 Hsub hHsub hcard_sub
      have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      rw [hpow]
      calc (a + 8) * (2 * 2 ^ (k - 1)) = 2 * ((a + 8) * 2 ^ (k - 1)) := by ring
        _ ≤ 2 * hom Hsub G := Nat.mul_le_mul_left 2 hih
        _ ≤ hom H' G := h2ge

-- Lemma weak-4leaves: doubleStar4 a b c d e with b,c,d,e ∈ {1,2} and t ≤ 3 (m ≥ 6)
set_option maxHeartbeats 800000 in
lemma hom_ds4_small_t_ge {m a b c d e : ℕ} (hm : 6 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH : H.IsTree)
    (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (he1 : 1 ≤ e) (he2 : e ≤ 2)
    (ht : (b - 1) + (c - 1) + (d - 1) + (e - 1) ≤ 3) :
    (a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 ≤ hom H (doubleStar4 a b c d e) := by
  classical
  let G := doubleStar4 a b c d e
  let tN : ℕ := (b - 1) + (c - 1) + (d - 1) + (e - 1)
  set t : ℝ := (tN : ℝ)
  set N : ℝ := 4 * (a : ℝ) + 8 + 2 * t
  have hN_pos : 0 < N := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    dsimp only [N]; linarith
  -- Vertex weights w and symmetric edge conductances cond
  let w : DS4 a b c d e → ℝ := fun
    | .mid _ => 4
    | .legB i => if i.val + 1 = b then 1 else 2
    | .legC i => if i.val + 1 = c then 1 else 2
    | .legD i => if i.val + 1 = d then 1 else 2
    | .legE i => if i.val + 1 = e then 1 else 2
  let cond : DS4 a b c d e → DS4 a b c d e → ℝ := fun x y =>
    match x, y with
    | .mid _, .mid _ => 2
    | _, _ => 1
  have hcond_symm : ∀ x y, cond x y = cond y x := fun x y => by cases x <;> cases y <;> rfl
  have hcond_pos : ∀ x y, 0 < cond x y := fun x y => by cases x <;> cases y <;> dsimp [cond] <;> norm_num
  have hw_pos : ∀ x, 0 < w x := fun x => by
    cases x <;> dsimp [w] <;> (try split_ifs) <;> norm_num
  -- Split sum over DS4 a b c d e
  have hsum_ds4 : ∀ f : DS4 a b c d e → ℝ,
      ∑ x : DS4 a b c d e, f x =
        (∑ p : Fin (a + 1), f (.mid p)) +
        (∑ i : Fin b, f (.legB i)) + (∑ i : Fin c, f (.legC i)) +
        (∑ i : Fin d, f (.legD i)) + (∑ i : Fin e, f (.legE i)) := fun f => by
    rw [← Fintype.sum_equiv (ds4EquivSum a b c d e).symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, ds4EquivSum, Equiv.coe_fn_symm_mk]
    ring
  -- Helper to evaluate sum over Fin L for L ∈ {1, 2}
  have hleg_sum : ∀ (L : ℕ) (hL1 : 1 ≤ L) (hL2 : L ≤ 2) (f : Fin L → ℝ) (v1 v2 : ℝ),
      (L = 1 → f ⟨0, hL1⟩ = v1) →
      ((h : L = 2) → f ⟨0, hL1⟩ = v2 ∧ f ⟨1, by omega⟩ = v1) →
      ∑ i : Fin L, f i = v1 + ((L - 1 : ℕ) : ℝ) * v2 := by
    intro L hL1 hL2 f v1 v2 h1 h2
    rcases (show L = 1 ∨ L = 2 by omega) with rfl | rfl
    · have h0 : (0 : Fin 1) = ⟨0, hL1⟩ := rfl
      rw [Fin.sum_univ_one, h0, h1 rfl]; norm_num
    · have h0 : (0 : Fin 2) = ⟨0, hL1⟩ := rfl
      have h1' : (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      rw [Fin.sum_univ_two, h0, h1', (h2 rfl).1, (h2 rfl).2]; norm_num; ring
  have hw_sum : ∑ x : DS4 a b c d e, w x = N := by
    rw [hsum_ds4 w]
    have hM : ∑ _p : Fin (a + 1), (4 : ℝ) = 4 * (a : ℝ) + 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hB : ∑ i : Fin b, w (.legB i) = 1 + ((b - 1 : ℕ) : ℝ) * 2 :=
      hleg_sum b hb1 hb2 (fun i => w (.legB i)) 1 2 (fun h => by simp [w, h]) (fun h => by simp [w, h])
    have hC : ∑ i : Fin c, w (.legC i) = 1 + ((c - 1 : ℕ) : ℝ) * 2 :=
      hleg_sum c hc1 hc2 (fun i => w (.legC i)) 1 2 (fun h => by simp [w, h]) (fun h => by simp [w, h])
    have hD : ∑ i : Fin d, w (.legD i) = 1 + ((d - 1 : ℕ) : ℝ) * 2 :=
      hleg_sum d hd1 hd2 (fun i => w (.legD i)) 1 2 (fun h => by simp [w, h]) (fun h => by simp [w, h])
    have hE : ∑ i : Fin e, w (.legE i) = 1 + ((e - 1 : ℕ) : ℝ) * 2 :=
      hleg_sum e he1 he2 (fun i => w (.legE i)) 1 2 (fun h => by simp [w, h]) (fun h => by simp [w, h])
    have ht_eq : ((b - 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + ((e - 1 : ℕ) : ℝ) = t := by
      dsimp only [t, tN]; push_cast; ring
    dsimp only [w] at hM ⊢
    rw [hM, hB, hC, hD, hE]; dsimp only [N]; linarith
  -- Verify conductance sum = w x and degree > 0 at every vertex
  have hcond_sum : ∀ x : DS4 a b c d e, ∑ y ∈ G.neighborFinset x, cond x y = w x := by
    intro x
    cases x with
    | mid p =>
      by_cases hp0 : p.val = 0
      · have hp_eq : p = ⟨0, Nat.succ_pos a⟩ := Fin.ext hp0
        rw [hp_eq, ds4_neighborFinset_mid_zero ha hb1 hc1,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        dsimp [cond, w]; norm_num
      · by_cases hpa : p.val = a
        · have hp_eq : p = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext hpa
          rw [hp_eq, ds4_neighborFinset_mid_last ha hd1 he1,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          dsimp [cond, w]; norm_num
        · have hp_lt : p.val < a := by have := p.isLt; omega
          rw [ds4_neighborFinset_mid_inner (by omega) hp_lt, Finset.sum_pair]
          · dsimp [cond, w]; norm_num
          · intro h; have := congrArg (fun z => match z with | .mid q => q.val | _ => 0) h; dsimp at this; omega
    | legB i =>
      rcases (show b = 1 ∨ b = 2 by omega) with hb_eq | hb_eq
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, ds4_neighborFinset_legB_one hb_eq, Finset.sum_singleton]; simp [cond, w, hb_eq]
      · by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi, ds4_neighborFinset_legB_two_zero hb_eq, Finset.sum_pair (by simp)]; simp [cond, w, hb_eq]; norm_num
        · have hi : i = ⟨1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, ds4_neighborFinset_legB_two_one hb_eq, Finset.sum_singleton]; simp [cond, w, hb_eq]
    | legC i =>
      rcases (show c = 1 ∨ c = 2 by omega) with hc_eq | hc_eq
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, ds4_neighborFinset_legC_one hc_eq, Finset.sum_singleton]; simp [cond, w, hc_eq]
      · by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi, ds4_neighborFinset_legC_two_zero hc_eq, Finset.sum_pair (by simp)]; simp [cond, w, hc_eq]; norm_num
        · have hi : i = ⟨1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, ds4_neighborFinset_legC_two_one hc_eq, Finset.sum_singleton]; simp [cond, w, hc_eq]
    | legD i =>
      rcases (show d = 1 ∨ d = 2 by omega) with hd_eq | hd_eq
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, ds4_neighborFinset_legD_one hd_eq, Finset.sum_singleton]; simp [cond, w, hd_eq]
      · by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi, ds4_neighborFinset_legD_two_zero hd_eq, Finset.sum_pair (by simp)]; simp [cond, w, hd_eq]; norm_num
        · have hi : i = ⟨1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, ds4_neighborFinset_legD_two_one hd_eq, Finset.sum_singleton]; simp [cond, w, hd_eq]
    | legE i =>
      rcases (show e = 1 ∨ e = 2 by omega) with he_eq | he_eq
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, ds4_neighborFinset_legE_one he_eq, Finset.sum_singleton]; simp [cond, w, he_eq]
      · by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi, ds4_neighborFinset_legE_two_zero he_eq, Finset.sum_pair (by simp)]; simp [cond, w, he_eq]; norm_num
        · have hi : i = ⟨1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, ds4_neighborFinset_legE_two_one he_eq, Finset.sum_singleton]; simp [cond, w, he_eq]
  have hdeg_pos : ∀ x : DS4 a b c d e, 0 < G.degree x := fun x => by
    by_contra h0
    have hemp : G.neighborFinset x = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; omega
    have := hcond_sum x
    rw [hemp, Finset.sum_empty] at this
    linarith [hw_pos x]
  let p : DS4 a b c d e → DS4 a b c d e → ℝ := fun x y => cond x y / w x
  let q : DS4 a b c d e → ℝ := fun x => w x / N
  have hp_pos : ∀ x y, G.Adj x y → 0 < p x y := fun x y _ => div_pos (hcond_pos x y) (hw_pos x)
  have hp_sum : ∀ x, ∑ y ∈ G.neighborFinset x, p x y = 1 := fun x => by
    simp only [p, ← Finset.sum_div, hcond_sum x, div_self (ne_of_gt (hw_pos x))]
  have hq_pos : ∀ x, 0 < q x := fun x => div_pos (hw_pos x) hN_pos
  have hq_sum : ∑ x : DS4 a b c d e, q x = 1 := by
    simp only [q, ← Finset.sum_div, hw_sum, div_self (ne_of_gt hN_pos)]
  have hq_stat : ∀ y, ∑ x ∈ G.neighborFinset y, q x * p x y = q y := fun y => by
    have hterm : ∀ x, q x * p x y = cond y x / N := fun x => by
      simp only [q, p, hcond_symm x y]
      have hwx : w x ≠ 0 := ne_of_gt (hw_pos x)
      field_simp
    simp_rw [hterm]
    rw [← Finset.sum_div, hcond_sum y]
  -- Apply hom_ge_exp_markov_two
  have hmarkov := hom_ge_exp_markov_two (by omega : 3 ≤ m) hH hdeg_pos p hp_pos hp_sum q hq_pos hq_sum hq_stat
  -- Evaluate the 3 entropy terms
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hHPQ : (∑ x : DS4 a b c d e, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) = Real.log 2 := by
    have hmul : ∑ x : DS4 a b c d e, w x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y) = N * Real.log 2 := by
      rw [hsum_ds4]
      let p0 : Fin (a + 1) := ⟨0, Nat.succ_pos a⟩
      let pa : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      have hne : pa ≠ p0 := fun h => by have := congrArg Fin.val h; simp [p0, pa] at this; omega
      have hmid_term0 : w (.mid p0) * ∑ y ∈ G.neighborFinset (.mid p0), p (.mid p0) y * Real.log (1 / p (.mid p0) y) =
          6 * Real.log 2 := by
        rw [ds4_neighborFinset_mid_zero ha hb1 hc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        dsimp [p, cond, w]
        norm_num [hlog4]; ring
      have hmid_terma : w (.mid pa) * ∑ y ∈ G.neighborFinset (.mid pa), p (.mid pa) y * Real.log (1 / p (.mid pa) y) =
          6 * Real.log 2 := by
        rw [ds4_neighborFinset_mid_last ha hd1 he1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        dsimp [p, cond, w]
        norm_num [hlog4]; ring
      have hmid_in : ∀ r ∈ (Finset.univ.erase p0).erase pa,
          w (.mid r) * ∑ y ∈ G.neighborFinset (.mid r), p (.mid r) y * Real.log (1 / p (.mid r) y) = 4 * Real.log 2 := by
        intro r hr
        have hra : r.val ≠ a := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
        have := r.isLt
        rw [ds4_neighborFinset_mid_inner (by omega) (by omega), Finset.sum_pair]
        · dsimp [p, cond, w]; norm_num; ring
        · intro h; have := congrArg (fun z => match z with | .mid q => q.val | _ => 0) h; dsimp at this; omega
      have hM : ∑ r : Fin (a + 1), w (.mid r) * ∑ y ∈ G.neighborFinset (.mid r), p (.mid r) y * Real.log (1 / p (.mid r) y) =
          (4 * (a : ℝ) + 8) * Real.log 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩),
          hmid_term0, hmid_terma, Finset.sum_congr rfl hmid_in, Finset.sum_const]
        have hcard : ((Finset.univ.erase p0).erase pa).card = a - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩),
            Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_fin]; omega
        rw [hcard, nsmul_eq_mul]
        have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha]; norm_num
        rw [ha_cast]; ring
      have hB : ∑ i : Fin b, w (.legB i) * ∑ y ∈ G.neighborFinset (.legB i), p (.legB i) y * Real.log (1 / p (.legB i) y) =
          0 + ((b - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum b hb1 hb2 _ 0 (2 * Real.log 2)
          (fun h => by rw [ds4_neighborFinset_legB_one h, Finset.sum_singleton]; simp [p, cond, w, h])
          (fun h => ⟨by rw [ds4_neighborFinset_legB_two_zero h, Finset.sum_pair (by simp)]; simp [p, cond, w, h]; norm_num; ring,
                     by rw [ds4_neighborFinset_legB_two_one h, Finset.sum_singleton]; simp [p, cond, w, h]⟩)
      have hC : ∑ i : Fin c, w (.legC i) * ∑ y ∈ G.neighborFinset (.legC i), p (.legC i) y * Real.log (1 / p (.legC i) y) =
          0 + ((c - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum c hc1 hc2 _ 0 (2 * Real.log 2)
          (fun h => by rw [ds4_neighborFinset_legC_one h, Finset.sum_singleton]; simp [p, cond, w, h])
          (fun h => ⟨by rw [ds4_neighborFinset_legC_two_zero h, Finset.sum_pair (by simp)]; simp [p, cond, w, h]; norm_num; ring,
                     by rw [ds4_neighborFinset_legC_two_one h, Finset.sum_singleton]; simp [p, cond, w, h]⟩)
      have hD : ∑ i : Fin d, w (.legD i) * ∑ y ∈ G.neighborFinset (.legD i), p (.legD i) y * Real.log (1 / p (.legD i) y) =
          0 + ((d - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum d hd1 hd2 _ 0 (2 * Real.log 2)
          (fun h => by rw [ds4_neighborFinset_legD_one h, Finset.sum_singleton]; simp [p, cond, w, h])
          (fun h => ⟨by rw [ds4_neighborFinset_legD_two_zero h, Finset.sum_pair (by simp)]; simp [p, cond, w, h]; norm_num; ring,
                     by rw [ds4_neighborFinset_legD_two_one h, Finset.sum_singleton]; simp [p, cond, w, h]⟩)
      have hE : ∑ i : Fin e, w (.legE i) * ∑ y ∈ G.neighborFinset (.legE i), p (.legE i) y * Real.log (1 / p (.legE i) y) =
          0 + ((e - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum e he1 he2 _ 0 (2 * Real.log 2)
          (fun h => by rw [ds4_neighborFinset_legE_one h, Finset.sum_singleton]; simp [p, cond, w, h])
          (fun h => ⟨by rw [ds4_neighborFinset_legE_two_zero h, Finset.sum_pair (by simp)]; simp [p, cond, w, h]; norm_num; ring,
                     by rw [ds4_neighborFinset_legE_two_one h, Finset.sum_singleton]; simp [p, cond, w, h]⟩)
      have ht_eq : ((b - 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + ((e - 1 : ℕ) : ℝ) = t := by
        dsimp only [t, tN]; push_cast; ring
      rw [hM, hB, hC, hD, hE]; dsimp only [N]; rw [← ht_eq]; ring
    have hdiv : (∑ x : DS4 a b c d e, q x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) =
        (∑ x : DS4 a b c d e, w x * ∑ y ∈ G.neighborFinset x, p x y * Real.log (1 / p x y)) / N := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by simp only [q]; ring
    rw [hdiv, hmul, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
  have hHDQ : (∑ x : DS4 a b c d e, q x * Real.log (G.degree x : ℝ)) =
      ((N - 12) * Real.log 2 + 8 * Real.log 3) / N := by
    have hmul : ∑ x : DS4 a b c d e, w x * Real.log (G.degree x : ℝ) =
        (N - 12) * Real.log 2 + 8 * Real.log 3 := by
      rw [hsum_ds4]
      let p0 : Fin (a + 1) := ⟨0, Nat.succ_pos a⟩
      let pa : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      have hne : pa ≠ p0 := fun h => by have := congrArg Fin.val h; simp [p0, pa] at this; omega
      have hdeg0 : G.degree (.mid p0) = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_zero ha hb1 hc1,
          Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have hdega : G.degree (.mid pa) = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_last ha hd1 he1,
          Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have hmid_in : ∀ r ∈ (Finset.univ.erase p0).erase pa, w (.mid r) * Real.log (G.degree (.mid r) : ℝ) = 4 * Real.log 2 := by
        intro r hr
        have hra : r.val ≠ a := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
        have := r.isLt
        have hd2 : G.degree (.mid r) = 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_mid_inner (by omega) (by omega), Finset.card_pair]
          intro h; have := congrArg (fun z => match z with | .mid q => q.val | _ => 0) h; dsimp at this; omega
        rw [hd2]; dsimp [w]
      have hM : ∑ r : Fin (a + 1), w (.mid r) * Real.log (G.degree (.mid r) : ℝ) =
          (4 * (a : ℝ) - 4) * Real.log 2 + 8 * Real.log 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩),
          hdeg0, hdega, Finset.sum_congr rfl hmid_in, Finset.sum_const]
        have hcard : ((Finset.univ.erase p0).erase pa).card = a - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ pa⟩),
            Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_fin]; omega
        rw [hcard, nsmul_eq_mul]
        have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha]; norm_num
        rw [ha_cast]; dsimp [w]; norm_num; ring
      have hB : ∑ i : Fin b, w (.legB i) * Real.log (G.degree (.legB i) : ℝ) =
          0 + ((b - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum b hb1 hb2 _ 0 (2 * Real.log 2)
          (fun h => by
            have hd1' : G.degree (.legB ⟨0, hb1⟩) = 1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legB_one h, Finset.card_singleton]
            rw [hd1']; simp)
          (fun h =>
            ⟨by
              have hd2' : G.degree (.legB ⟨0, hb1⟩) = 2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legB_two_zero h, Finset.card_pair (by simp)]
              rw [hd2']; simp [w, h],
             by
              have hd1' : G.degree (.legB ⟨1, by omega⟩) = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legB_two_one h, Finset.card_singleton]
              rw [hd1']; simp⟩)
      have hC : ∑ i : Fin c, w (.legC i) * Real.log (G.degree (.legC i) : ℝ) =
          0 + ((c - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum c hc1 hc2 _ 0 (2 * Real.log 2)
          (fun h => by
            have hd1' : G.degree (.legC ⟨0, hc1⟩) = 1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legC_one h, Finset.card_singleton]
            rw [hd1']; simp)
          (fun h =>
            ⟨by
              have hd2' : G.degree (.legC ⟨0, hc1⟩) = 2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legC_two_zero h, Finset.card_pair (by simp)]
              rw [hd2']; simp [w, h],
             by
              have hd1' : G.degree (.legC ⟨1, by omega⟩) = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legC_two_one h, Finset.card_singleton]
              rw [hd1']; simp⟩)
      have hD : ∑ i : Fin d, w (.legD i) * Real.log (G.degree (.legD i) : ℝ) =
          0 + ((d - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum d hd1 hd2 _ 0 (2 * Real.log 2)
          (fun h => by
            have hd1' : G.degree (.legD ⟨0, hd1⟩) = 1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legD_one h, Finset.card_singleton]
            rw [hd1']; simp)
          (fun h =>
            ⟨by
              have hd2' : G.degree (.legD ⟨0, hd1⟩) = 2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legD_two_zero h, Finset.card_pair (by simp)]
              rw [hd2']; simp [w, h],
             by
              have hd1' : G.degree (.legD ⟨1, by omega⟩) = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legD_two_one h, Finset.card_singleton]
              rw [hd1']; simp⟩)
      have hE : ∑ i : Fin e, w (.legE i) * Real.log (G.degree (.legE i) : ℝ) =
          0 + ((e - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum e he1 he2 _ 0 (2 * Real.log 2)
          (fun h => by
            have hd1' : G.degree (.legE ⟨0, he1⟩) = 1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legE_one h, Finset.card_singleton]
            rw [hd1']; simp)
          (fun h =>
            ⟨by
              have hd2' : G.degree (.legE ⟨0, he1⟩) = 2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legE_two_zero h, Finset.card_pair (by simp)]
              rw [hd2']; simp [w, h],
             by
              have hd1' : G.degree (.legE ⟨1, by omega⟩) = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ds4_neighborFinset_legE_two_one h, Finset.card_singleton]
              rw [hd1']; simp⟩)
      have ht_eq : ((b - 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + ((e - 1 : ℕ) : ℝ) = t := by
        dsimp only [t, tN]; push_cast; ring
      rw [hM, hB, hC, hD, hE]; dsimp only [N]; rw [← ht_eq]; ring
    have hdiv : (∑ x : DS4 a b c d e, q x * Real.log (G.degree x : ℝ)) =
        (∑ x : DS4 a b c d e, w x * Real.log (G.degree x : ℝ)) / N := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by simp only [q]; ring
    rw [hdiv, hmul]
  have hHQ : (∑ x : DS4 a b c d e, q x * Real.log (1 / q x)) =
      Real.log (N / 4) + ((8 + 2 * t) / N) * Real.log 2 := by
    have hrewrite : (∑ x : DS4 a b c d e, q x * Real.log (1 / q x)) =
        Real.log N - (∑ x : DS4 a b c d e, w x * Real.log (w x)) / N := by
      have hterm : ∀ x : DS4 a b c d e, q x * Real.log (1 / q x) =
          q x * Real.log N - (w x * Real.log (w x)) / N := fun x => by
        have h1q : 1 / q x = N / w x := by
          have hwx := ne_of_gt (hw_pos x); have hN := ne_of_gt hN_pos; simp only [q]; field_simp
        rw [h1q, Real.log_div (ne_of_gt hN_pos) (ne_of_gt (hw_pos x))]
        simp only [q]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, Finset.sum_div]
    rw [hrewrite]
    have hwlogw : ∑ x : DS4 a b c d e, w x * Real.log (w x) = (2 * N - 8 - 2 * t) * Real.log 2 := by
      rw [hsum_ds4]
      have hM : ∑ _p : Fin (a + 1), (4 : ℝ) * Real.log 4 = (8 * (a : ℝ) + 8) * Real.log 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlog4]; push_cast; ring
      have hB : ∑ i : Fin b, w (.legB i) * Real.log (w (.legB i)) = 0 + ((b - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum b hb1 hb2 _ 0 (2 * Real.log 2) (fun h => by simp [w, h]) (fun h => by simp [w, h])
      have hC : ∑ i : Fin c, w (.legC i) * Real.log (w (.legC i)) = 0 + ((c - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum c hc1 hc2 _ 0 (2 * Real.log 2) (fun h => by simp [w, h]) (fun h => by simp [w, h])
      have hD : ∑ i : Fin d, w (.legD i) * Real.log (w (.legD i)) = 0 + ((d - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum d hd1 hd2 _ 0 (2 * Real.log 2) (fun h => by simp [w, h]) (fun h => by simp [w, h])
      have hE : ∑ i : Fin e, w (.legE i) * Real.log (w (.legE i)) = 0 + ((e - 1 : ℕ) : ℝ) * (2 * Real.log 2) :=
        hleg_sum e he1 he2 _ 0 (2 * Real.log 2) (fun h => by simp [w, h]) (fun h => by simp [w, h])
      have ht_eq : ((b - 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + ((e - 1 : ℕ) : ℝ) = t := by
        dsimp only [t, tN]; push_cast; ring
      dsimp only [w] at hM ⊢
      rw [hM, hB, hC, hD, hE]; dsimp only [N]; rw [← ht_eq]; ring
    rw [hwlogw, Real.log_div (ne_of_gt hN_pos) (by norm_num), hlog4]
    have hN_ne := ne_of_gt hN_pos
    field_simp; ring
  -- Combine in hmarkov
  rw [hHQ, hHDQ, hHPQ] at hmarkov
  -- Numeric bounds: log 2 < 1 and 21/2 ≤ 16 log 3 - 10 log 2
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h := Real.log_lt_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  have hnum_21 : (21 : ℝ) / 2 ≤ 16 * Real.log 3 - 10 * Real.log 2 := by
    have hexp1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp21 : Real.exp 21 < (2.72 : ℝ) ^ 21 := by
      have hpow : Real.exp 21 = (Real.exp 1) ^ 21 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hrat : (2.72 : ℝ) ^ 21 < (3 : ℝ) ^ 32 / (2 : ℝ) ^ 20 := by norm_num
    have hlt : Real.exp 21 < (3 : ℝ) ^ 32 / (2 : ℝ) ^ 20 := hexp21.trans hrat
    have hlog := Real.log_lt_log (Real.exp_pos 21) hlt
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have ht_le3 : t ≤ 3 := by dsimp only [t, tN]; exact_mod_cast ht
  have hgap : (17 : ℝ) / 4 + 2 * t ≤ 16 * Real.log 3 - (16 - 2 * t) * Real.log 2 := by
    have h1 : 0 ≤ (3 - t) * (2 - 2 * Real.log 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- Compare log(target) to hmarkov LHS
  have hm_cast : ((m - 3 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - 2 := by
    have : (m - 3) + 2 = m - 1 := by omega
    have h := congrArg (Nat.cast (R := ℝ)) this
    push_cast at h; linarith
  have hmarkov2 : Real.log (N / 4) + ((17 : ℝ) / 4 + 2 * t) / N + ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (hom H G : ℝ) := by
    have hdiv_le : ((17 : ℝ) / 4 + 2 * t) / N ≤ (16 * Real.log 3 - (16 - 2 * t) * Real.log 2) / N :=
      div_le_div_of_nonneg_right hgap (le_of_lt hN_pos)
    have halg : Real.log (N / 4) + ((8 + 2 * t) / N) * Real.log 2 +
          2 * (((N - 12) * Real.log 2 + 8 * Real.log 3) / N) + ((m - 3 : ℕ) : ℝ) * Real.log 2 =
        Real.log (N / 4) + (16 * Real.log 3 - (16 - 2 * t) * Real.log 2) / N +
          ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hm_cast]
      have hN_ne := ne_of_gt hN_pos
      field_simp; ring
    linarith
  have htgt_cast : (((a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 : ℕ) : ℝ) ≤
      ((N / 4) * (1 + ((17 : ℝ) / 4 + 2 * t) / N)) * (2 : ℝ) ^ (m - 1) := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      have : (2 : ℕ) ^ 5 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hR : ((2 ^ 5 : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hR; linarith
    have habcde : ((a + b + c + d + e - 1 : ℕ) : ℝ) = (a : ℝ) + 3 + t := by
      have hnat : a + b + c + d + e - 1 = a + 3 + tN := by dsimp only [tN]; omega
      rw [hnat]; dsimp only [t]; push_cast; ring
    have hN_ne := ne_of_gt hN_pos
    have hsimp : (N / 4) * (1 + ((17 : ℝ) / 4 + 2 * t) / N) = (a : ℝ) + 3 + t + 1 / 16 := by
      field_simp; dsimp only [N]; ring
    rw [hsimp]
    push_cast
    rw [habcde]
    nlinarith
  have hlog_tgt : Real.log (((a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 : ℕ) : ℝ) ≤
      Real.log (N / 4) + ((17 : ℝ) / 4 + 2 * t) / N + ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
    have hpos1 : (0 : ℝ) < (((a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (((a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 : ℕ) : ℝ) ≤
        Real.log (((N / 4) * (1 + ((17 : ℝ) / 4 + 2 * t) / N)) * (2 : ℝ) ^ (m - 1)) :=
      Real.log_le_log hpos1 htgt_cast
    have hpos_fac : 0 < 1 + ((17 : ℝ) / 4 + 2 * t) / N := by
      have htR : 0 ≤ t := Nat.cast_nonneg _
      have : 0 < ((17 : ℝ) / 4 + 2 * t) / N := div_pos (by linarith) hN_pos
      linarith
    have h2 : Real.log (((N / 4) * (1 + ((17 : ℝ) / 4 + 2 * t) / N)) * (2 : ℝ) ^ (m - 1)) =
        Real.log (N / 4) + Real.log (1 + ((17 : ℝ) / 4 + 2 * t) / N) + ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hpos_fac), Real.log_pow]
    have h3 : Real.log (1 + ((17 : ℝ) / 4 + 2 * t) / N) ≤ ((17 : ℝ) / 4 + 2 * t) / N := by
      have := Real.log_le_sub_one_of_pos hpos_fac; linarith
    linarith
  have hhom_pos : 0 < (hom H G : ℝ) := by
    have : 0 < hom H G := by
      rw [hom_eq_sum_homRoot H ⟨0, by omega⟩ G]
      rcases exists_rtree_of_isTree m H hH (Fintype.card_fin m) ⟨0, by omega⟩ with ⟨t0, _, _, ht0⟩
      have : Nonempty (DS4 a b c d e) := ⟨.mid ⟨0, Nat.succ_pos a⟩⟩
      refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
      rw [← ht0 G x]; exact RTree.homVec_pos hdeg_pos t0 x
    exact_mod_cast this
  have hreal_le : (((a + b + c + d + e - 1) * 2 ^ (m - 1) + 2 : ℕ) : ℝ) ≤ (hom H G : ℝ) := by
    have hexp := Real.exp_le_exp.mpr (hlog_tgt.trans hmarkov2)
    rwa [Real.exp_log (by positivity), Real.exp_log hhom_pos] at hexp
  exact_mod_cast hreal_le

/-! ### Module F: Final Assembly of Lin's Tree Endomorphism Conjecture -/

lemma tree_endomorphism_main (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Nat.card (SimpleGraph.pathGraph n →g SimpleGraph.pathGraph n) ≤ Nat.card (T →g T) ∧
      Nat.card (T →g T) ≤ Nat.card (starGraph n →g starGraph n) := by
  classical
  change hom (pathG n) (pathG n) ≤ hom T T ∧ hom T T ≤ hom (starG n) (starG n)
  refine ⟨?_, hom_self_le_starG hT⟩
  have hn1 : 1 ≤ n := by
    rcases hT.connected.nonempty with ⟨x⟩; exact Nat.pos_of_ne_zero (by have := x.isLt; omega)
  by_cases hn2 : n < 2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hiso : T ≃g pathG 1 :=
      { toEquiv := Equiv.refl (Fin 1)
        map_rel_iff' := fun {x y} => by
          fin_cases x; fin_cases y
          simp [pathG, SimpleGraph.pathGraph_adj] }
    exact le_of_eq (hom_congr hiso hiso).symm
  · have hn2' : 2 ≤ n := by omega
    let L := Finset.univ.filter fun v : Fin n => T.degree v = 1
    by_cases hL2 : L.card ≤ 2
    · rcases isTree_two_leaves_iso_path hn2' hT hL2 with ⟨e⟩
      exact le_of_eq (hom_congr e e).symm
    · have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
      have hedge := hT.card_edgeFinset
      simp only [Fintype.card_fin] at hedge
      have hdeg_pos : ∀ v : Fin n, 1 ≤ T.degree v := fun v => by
        have hne : ∃ w : Fin n, w ≠ v := by
          by_cases hv : v.val = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        rcases hne with ⟨w, hw⟩
        cases hp : treePath hT v w with
        | nil => exact absurd rfl hw.symm
        | @cons _ u _ hvu _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr hvu⟩
      have hn4 : 4 ≤ n := by
        by_contra hlt
        have hn3 : n = 2 ∨ n = 3 := by omega
        rcases hn3 with rfl | rfl
        · have : L.card ≤ 2 := (Finset.card_filter_le _ _).trans (by simp)
          omega
        · have h3sum : T.degree 0 + T.degree 1 + T.degree 2 = 4 := by
            have := Fin.sum_univ_three (fun v => T.degree v); omega
          have h0 := hdeg_pos 0; have h1 := hdeg_pos 1; have h2 := hdeg_pos 2
          have hnot : ¬ (T.degree 0 = 1 ∧ T.degree 1 = 1 ∧ T.degree 2 = 1) := by omega
          have hcard_le : L.card ≤ 2 := by
            by_contra h3
            have hL3 : L.card = 3 := by
              have : L.card ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
              omega
            have hLuniv : L = Finset.univ := Finset.eq_univ_of_card L (by simp [hL3])
            have h0in : (0 : Fin 3) ∈ L := by rw [hLuniv]; exact Finset.mem_univ 0
            have h1in : (1 : Fin 3) ∈ L := by rw [hLuniv]; exact Finset.mem_univ 1
            have h2in : (2 : Fin 3) ∈ L := by rw [hLuniv]; exact Finset.mem_univ 2
            have ha0 : T.degree 0 = 1 := (Finset.mem_filter.mp h0in).2
            have ha1 : T.degree 1 = 1 := (Finset.mem_filter.mp h1in).2
            have ha2 : T.degree 2 = 1 := (Finset.mem_filter.mp h2in).2
            exact hnot ⟨ha0, ha1, ha2⟩
          omega
      by_cases hL3 : L.card = 3
      · exact (hom_pathG_le_hom_tree_pathG hn2' hT).trans (hom_tree_le_self_of_three_leaves hn4 hT hL3)
      · have hL4 : 4 ≤ L.card := by omega
        -- Chain hom P_n P_n ≤ hom T P_n ≤ hom S_n P_n = (n - 2) * 2^(n - 1) + 2 ≤ hom T T
        have hupper_path : hom (pathG n) (pathG n) ≤ (n - 2) * 2 ^ (n - 1) + 2 := by
          calc hom (pathG n) (pathG n) ≤ hom T (pathG n) := hom_pathG_le_hom_tree_pathG hn2' hT
            _ ≤ hom (starG n) (pathG n) := hom_le_hom_starG hn1 hT (pathG n)
            _ = (n - 2) * 2 ^ (n - 1) + 2 := hom_starG_pathG hn1 hn2'
        suffices htarget : (n - 2) * 2 ^ (n - 1) + 2 ≤ hom T T from hupper_path.trans htarget
        by_cases hcond : (∃ v : Fin n, 4 ≤ T.degree v) ∨
            3 ≤ (Finset.univ.filter fun v : Fin n => T.degree v = 3).card
        · exact hom_ge_of_prod_deg_pow_ge hn2' hn2' hT hT
            (prod_deg_pow_deg_ge_of_deg4_or_three_deg3 hn2' hT hcond)
        · push Not at hcond
          rcases hcond with ⟨hdeg_le3, hc3_lt⟩
          let D3 := Finset.univ.filter fun v : Fin n => T.degree v = 3
          let D2 := Finset.univ.filter fun v : Fin n => T.degree v = 2
          -- Degree sum identity: ∑ (deg v - 2) = -2 forces D3.card = L.card - 2 ≥ 2, so D3.card = 2 and L.card = 4
          have hdeg_Z : ∑ v : Fin n, ((T.degree v : ℤ) - 2) = -2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h1 : (∑ v : Fin n, (T.degree v : ℤ)) = 2 * ((n : ℤ) - 1) := by
              have : ∑ v : Fin n, T.degree v = 2 * (n - 1) := by omega
              have hcast : ((∑ v : Fin n, T.degree v : ℕ) : ℤ) = ((2 * (n - 1) : ℕ) : ℤ) := congrArg Nat.cast this
              push_cast at hcast
              have hn1Z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
              rw [hn1Z] at hcast; exact hcast
            linarith
          have hpart : ∑ v : Fin n, ((T.degree v : ℤ) - 2) = (D3.card : ℤ) - (L.card : ℤ) := by
            have hdisj1 : Disjoint L D3 := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp only [L, D3, Finset.mem_filter] at h1 h2; omega
            have hdisj2 : Disjoint (L ∪ D3) D2 := by
              rw [Finset.disjoint_left]; intro v h1 h2
              simp only [L, D3, D2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
            have huniv : (L ∪ D3) ∪ D2 = Finset.univ := by
              ext v; simp only [L, D3, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have := hdeg_pos v; have := hdeg_le3 v; omega
            rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
            have hL_s : ∑ v ∈ L, ((T.degree v : ℤ) - 2) = -(L.card : ℤ) := by
              have hLc : ∀ v ∈ L, ((T.degree v : ℤ) - 2) = -1 := fun v hv => by
                have := (Finset.mem_filter.mp hv).2; omega
              rw [Finset.sum_congr rfl hLc, Finset.sum_const, nsmul_eq_mul]; ring
            have hD3_s : ∑ v ∈ D3, ((T.degree v : ℤ) - 2) = (D3.card : ℤ) := by
              have hD3c : ∀ v ∈ D3, ((T.degree v : ℤ) - 2) = 1 := fun v hv => by
                have := (Finset.mem_filter.mp hv).2; omega
              rw [Finset.sum_congr rfl hD3c, Finset.sum_const, nsmul_eq_mul]; ring
            have hD2_s : ∑ v ∈ D2, ((T.degree v : ℤ) - 2) = 0 := by
              rw [Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp hv).2; omega]
            linarith
          have hD3_lt : D3.card < 3 := hc3_lt
          have hD3_eq2 : D3.card = 2 := by omega
          have hn6 : 6 ≤ n := by
            have hdisj : Disjoint L D3 := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp only [L, D3, Finset.mem_filter] at h1 h2; omega
            have hsub : (L ∪ D3).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hsub
            omega
          rcases Finset.card_eq_two.mp hD3_eq2 with ⟨x, y, hxy, hD3_set⟩
          have hxin : x ∈ D3 := by rw [hD3_set]; simp
          have hyin : y ∈ D3 := by rw [hD3_set]; simp
          have hdx : T.degree x = 3 := (Finset.mem_filter.mp hxin).2
          have hdy : T.degree y = 3 := (Finset.mem_filter.mp hyin).2
          have hdeg_other : ∀ v : Fin n, v ≠ x → v ≠ y → T.degree v ≤ 2 := fun v hvx hvy => by
            have hnot3 : T.degree v ≠ 3 := by
              intro h3
              have hmem : v ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
              rw [hD3_set, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl <;> contradiction
            have := hdeg_le3 v; omega
          rcases isTree_two_deg3_iso_ds4 hn6 hT ⟨x, y, hxy, hdx, hdy, hdeg_other⟩ with
            ⟨a, b, c, d, e, ha, hb, hc, hd, he, hsum_n, ⟨iso⟩⟩
          have hhom_iso : hom T T = hom T (doubleStar4 a b c d e) := hom_congr SimpleGraph.Iso.refl iso
          rw [hhom_iso]
          rcases hom_ds4_reduce_all_legs hn1 hT ha hb hc hd he with
            ⟨a', b', c', d', e', ha', hb'1, hb'2, hc'1, hc'2, hd'1, hd'2, he'1, he'2, hsum', hred⟩
          refine le_trans ?_ hred
          by_cases ht3 : (b' - 1) + (c' - 1) + (d' - 1) + (e' - 1) ≤ 3
          · have hmain := hom_ds4_small_t_ge hn6 hT ha' hb'1 hb'2 hc'1 hc'2 hd'1 hd'2 he'1 he'2 ht3
            have hcoef : a' + b' + c' + d' + e' - 1 = n - 2 := by omega
            rwa [hcoef] at hmain
          · have hb2 : b' = 2 := by omega
            have hc2 : c' = 2 := by omega
            have hd2 : d' = 2 := by omega
            have he2 : e' = 2 := by omega
            subst hb2 hc2 hd2 he2
            have hall2 := hom_ds4_all_two_ge hn2' ha' hT
            have ha_n : a' + 8 = n - 1 := by omega
            rw [ha_n] at hall2
            have h2pow : 2 ≤ 2 ^ (n - 1) := by
              have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              simpa using this
            have hstep : (n - 2) * 2 ^ (n - 1) + 2 ≤ (n - 1) * 2 ^ (n - 1) := by
              have : (n - 1) * 2 ^ (n - 1) = (n - 2) * 2 ^ (n - 1) + 2 ^ (n - 1) := by
                have hn1' : n - 1 = (n - 2) + 1 := by omega
                rw [hn1', add_mul, one_mul]
              omega
            exact hstep.trans hall2

end TreeEndoProof

theorem OMA.solution :
    type_of% @OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.main :=
  TreeEndoProof.tree_endomorphism_main
