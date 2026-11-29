import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

/-!
# Removing both degree defects before rooting a hexagon

The first remaining assertion is a girth bound on a strictly smaller graph with
total one-sided degree deficit at most four. The second only concerns a six-cycle
all of whose vertices have degree at least three in the original graph.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

open SimpleGraph Finset
open scoped Classical

/-- The total degree loss across an induced cut is at most the sum of the
degrees of the removed vertices. All retained vertices initially meet the floor. -/
theorem inducedDeficitBudget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (d : ℕ) (good : ∀ v ∈ S, d ≤ G.degree v) :
    ∑ v : S, (d - (G.induce S).degree v) ≤ ∑ u ∈ Sᶜ.toFinset, G.degree u := by
  classical
  let D := Sᶜ.toFinset
  have loss (v : S) : d - (G.induce S).degree v ≤ (D.filter (G.Adj v.val)).card := by
    have keep := congrArg Finset.card (G.map_neighborFinset_induce v)
    rw [card_map, card_neighborFinset_eq_degree] at keep
    have split : (G.neighborFinset v.val ∩ S.toFinset) ∪ (D.filter (G.Adj v.val)) =
        G.neighborFinset v.val := by ext z; simp [D]; tauto
    have dis : Disjoint (G.neighborFinset v.val ∩ S.toFinset) (D.filter (G.Adj v.val)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (Set.mem_toFinset.mp (mem_filter.mp hz').1) (Set.mem_toFinset.mp (mem_inter.mp hz).2)
    have count := card_union_of_disjoint dis
    rw [split, card_neighborFinset_eq_degree, ← keep] at count
    have := good v v.property
    omega
  have flip := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset S)) (t := D) (fun (v : S) u => G.Adj v.val u)
  have pay (u : V) (_ : u ∈ D) :
      (univ.filter (fun v : S => G.Adj v.val u)).card ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun (v : S) => v.val)
    · intro v h
      exact (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
    · exact fun _ _ _ _ eq => Subtype.ext eq
  exact (sum_le_sum (fun v _ => loss v)).trans (flip.trans_le (sum_le_sum pay))

/-- The girth problem after removing the defects. Isolated vertices are
allowed and their degree deficit is counted. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (b : Bool),
    2 ≤ Fintype.card V → Fintype.card V ≤ 63 → (∀ v, c v = b → 3 ≤ G.degree v) →
    (∑ v, (3 - G.degree v)) ≤ 4 →
    (∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) →
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16

/-- The remaining rooted case requires an entirely degree-three-or-higher
hexagon, even when the original two defects lie close to each other. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (s t : W),
    Fintype.card W ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) →
    (J.induce {i | i ≠ s}).Connected → (∃ c : J.Coloring Bool, c s = c t) →
    (3 ≤ J.degree t ∨ ∃ v, v ≠ s ∧ v ≠ t ∧ 4 ≤ J.degree v) →
    (∃ (w : W) (p : J.Walk w w), p.IsCycle ∧ p.length = 6 ∧ ∀ u ∈ p.support, 3 ≤ J.degree u) →
    ∃ (k : ℕ) (v : W) (q : J.Walk v v), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro girth rooted V fin J dec s t cap st ds dt rest conn col irregular
  obtain ⟨c, eqcolor⟩ := col
  let S : Set V := {v | 3 ≤ J.degree v}
  let K := J.induce S
  let : DecidableRel K.Adj := inferInstanceAs (DecidableRel (J.induce S).Adj)
  let inc : K →g J := ⟨Subtype.val, fun e => e⟩
  have inj : Function.Injective inc := Subtype.val_injective
  let ck : K.Coloring Bool := c.comp inc
  have notS : s ∉ S := by simp [S, ds]
  have smaller := Fintype.card_subtype_lt (p := fun v => v ∈ S) notS
  change Fintype.card S < Fintype.card V at smaller
  have colorDef {v : V} (bad : v ∉ S) : c v = c s := by
    by_cases vs : v = s
    · simp [vs]
    · by_cases vt : v = t
      · simpa [vt] using eqcolor.symm
      · exact (bad (rest v vs vt)).elim
  have floor (v : S) (cv : ck v = c s) : 3 ≤ K.degree v := by
    have incl : J.neighborSet v.val ⊆ S := by
      intro u hu
      by_contra bad
      exact c.valid hu (cv.trans (colorDef bad).symm)
    change 3 ≤ (J.induce S).degree v
    exact (J.degree_induce_of_neighborSet_subset incl).ge.trans' v.property
  have two : 2 ≤ Fintype.card S := by
    have incl : J.neighborFinset s ⊆ S.toFinset := by
      intro v hv
      apply Set.mem_toFinset.mpr
      by_contra bad
      exact c.valid ((J.mem_neighborFinset ..).mp hv) (colorDef bad).symm
    have cnt := card_le_card incl
    rw [card_neighborFinset_eq_degree, ds, Set.toFinset_card] at cnt
    exact cnt
  have bound := inducedDeficitBudget J S 3 (fun _ h => h)
  have charge : (∑ u ∈ Sᶜ.toFinset, J.degree u) ≤ 4 := by
    have low (u : V) (m : u ∈ Sᶜ.toFinset) : J.degree u ≤ 2 := by
      have h : ¬3 ≤ J.degree u := Set.mem_toFinset.mp m
      omega
    have incl : Sᶜ.toFinset ⊆ {s,t} := by
      intro u m
      have l := low u m
      by_contra no
      simp only [mem_insert, mem_singleton, not_or] at no
      have := rest u no.1 no.2
      omega
    have size := (card_le_card incl).trans (card_insert_le s {t})
    have pay := sum_le_sum low
    simp only [card_singleton, sum_const, smul_eq_mul] at size pay
    omega
  have budget : (∑ v, (3 - K.degree v)) ≤ 4 := by
    exact bound.trans charge
  have lift {v : S} {p : K.Walk v v} (hp : p.IsCycle) : (p.map inc).IsCycle :=
    (Walk.isCycle_map_iff_of_injective inj).mpr hp
  by_cases short : ∀ v (p : K.Walk v v), p.IsCycle → 8 < p.length
  · obtain ⟨v,p,hp,lp⟩ := girth S K ck (c s) two (by omega) floor budget short
    exact ⟨4,v.val,p.map inc,by decide,lift hp, by simpa using lp⟩
  · push Not at short
    obtain ⟨v,p,hp,lp⟩ := short
    have parity := ck.even_length_iff_congr p
    have even : Even p.length := parity.mpr (by rfl)
    obtain ⟨m, hm⟩ := even
    have lower := hp.three_le_length
    have lengths : p.length = 4 ∨ p.length = 6 ∨ p.length = 8 := by omega
    rcases lengths with four | six | eight
    · exact ⟨2,v.val,p.map inc,by decide,lift hp, by simpa using four⟩
    · apply rooted V J s t cap st ds dt rest conn ⟨c,eqcolor⟩ irregular
      refine ⟨v.val,p.map inc,lift hp,by simpa using six,?_⟩
      intro u hu
      rw [Walk.support_map] at hu
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      exact x.property
    · exact ⟨3,v.val,p.map inc,by decide,lift hp, by simpa using eight⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
