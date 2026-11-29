import OMAStatements.S_mo_99770

/-!
The bipartite upper bound enumerates blocks that share at most one point with
every previously chosen block. Empty and singleton blocks may repeat.
The construction step seeks a finite edge list beating this computable bound.
It tests all injective cyclic labelings of lengths three, four and five.

The order filter keeps every genuine witness. For a candidate on
2(q²+q+1) vertices, the irregular Moore bound gives at most (q+1)(q²+q+1)
edges. A projective plane of order q attains it by a bipartite incidence graph.
The filter applies even to a plane whose order is not known to be a prime power.

Credit: @dotneet. The irregular Moore bound is due to Alon, Hoory and Linial
(Graphs and Combinatorics 18, 2002). Gerhard Paseman discusses the Fano-plane
example and block designs in the original MathOverflow discussion.
-/

namespace OMA.R_mo_99770_R1
open SimpleGraph OMA.S_mo_99770
open scoped SimpleGraph

private theorem girth_of_test {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (test : ∀ k : Fin 3, ∀ f : Fin (k.val+3) → Fin n, Function.Injective f →
      ∃ u v, ((u-v).val = 1 ∨ (v-u).val = 1) ∧ s(f u, f v) ∉ E) :
    HasGirthAtLeastSix (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))) := by
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  intro v w hw
  by_contra small
  have lo := hw.three_le_length
  let k : Fin 3 := ⟨w.length-3,by omega⟩
  have hk : w.length = k.val+3 := by dsimp [k]; omega
  have hc : SimpleGraph.cycleGraph (k.val+3) ⊑ G :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < k.val+3)).mpr ⟨v,w,hw,hk⟩
  obtain ⟨f,hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp hc
  obtain ⟨u,v,hedge,absent⟩ := test k f f.injective
  exact absent (hf (SimpleGraph.cycleGraph_adj'.mpr hedge)).1

/-- Every simple bipartite graph of girth at least six is bounded by the
maximum score of the rectangle-free packing recurrence over all part sizes. -/
def H1 : Prop :=
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  ∀ n (G : SimpleGraph (Fin n)), HasGirthAtLeastSix G → G.Colorable 2 →
    G.edgeSet.ncard ≤ bound n

/-- A finite edge list at a positive order passes the short-cycle, packing,
and Moore-equality order tests. -/
def H2 : Prop :=
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  ∃ (n : ℕ) (E : Finset (Sym2 (Fin n))),
    decide (0 < n ∧
      (∀ q : Fin (n+1), 1 ≤ q.val → n = 2*(q.val^2+q.val+1) →
        bound n < (q.val+1)*(q.val^2+q.val+1)) ∧
      (∀ e ∈ E, ¬e.IsDiag) ∧
      (∀ k : Fin 3, ∀ f : Fin (k.val+3) → Fin n, Function.Injective f →
        ∃ u v, ((u-v).val = 1 ∨ (v-u).val = 1) ∧ s(f u, f v) ∉ E) ∧
      bound n < E.card) = true

theorem main : H1 → H2 → type_of% @OMA.S_mo_99770.main := by
  intro bound candidate
  obtain ⟨n,E,passed⟩ := candidate
  obtain ⟨hn,_,hloop,hshort,hbig⟩ := of_decide_eq_true passed
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  have hg : HasGirthAtLeastSix G := girth_of_test E hshort
  have edges : G.edgeSet = ↑E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨And.left,fun h => ⟨h,hloop e h⟩⟩
  refine ⟨n,hn,?_⟩
  intro H hH hb
  have lower := hH.2 G hg
  rw [edges, Set.ncard_coe_finset] at lower
  exact (not_lt_of_ge ((lower.trans (bound n H hH.1 hb)))) hbig

end OMA.R_mo_99770_R1
