import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1
import Mathlib

-- Step H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1
-- Credit: @gblacher2
-- Two distinct four-point lines share at most one point, so the triangles chosen on them are
-- edge-disjoint and there are as many of them as lines.

open EuclideanGeometry SimpleGraph
open scoped Classical

namespace Erdos101TriangleStep

lemma line_unique {L : AffineSubspace ℝ ℝ²} {p q x y : ℝ²} (hpq : p ≠ q)
    (hL : line[ℝ, p, q] = L) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  subst hL
  have hc : Collinear ℝ ({x, y, p, q} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hx hy
  have h1 := hc.affineSpan_eq_of_ne (p₁ := x) (p₂ := y) (by simp) (by simp) hxy
  have h2 := hc.affineSpan_eq_of_ne (p₁ := p) (p₂ := q) (by simp) (by simp) hpq
  rw [h1, h2]

lemma rich_line_unique {T : Finset ℝ²} {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hL' : L' ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {x y : ℝ²} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) (hx' : x ∈ L') (hy' : y ∈ L') :
    L = L' := by
  obtain ⟨⟨p, _, q, _, hpq, he⟩, _⟩ := hL
  obtain ⟨⟨p', _, q', _, hpq', he'⟩, _⟩ := hL'
  rw [← line_unique hpq he hx hy hxy, ← line_unique hpq' he' hx' hy' hxy]

end Erdos101TriangleStep

open Erdos101TriangleStep in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1.H1 := by
  intro T G ε hε hcov
  have hfin : (linesWithPointsFor 4 (T : Set ℝ²)).Finite :=
    OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T
  choose! f hf using hcov
  have hmem : ∀ L ∈ hfin.toFinset, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => hfin.mem_toFinset.mp hL
  have key : ∀ L ∈ hfin.toFinset, ∀ L' ∈ hfin.toFinset, ∀ u v : T, u ≠ v →
      u ∈ f L → v ∈ f L → u ∈ f L' → v ∈ f L' → L = L' := by
    intro L hL L' hL' u v huv hu hv hu' hv'
    exact rich_line_unique (hmem L hL) (hmem L' hL') (fun h => huv (Subtype.ext h))
      ((hf L (hmem L hL)).2 u hu) ((hf L (hmem L hL)).2 v hv)
      ((hf L' (hmem L' hL')).2 u hu') ((hf L' (hmem L' hL')).2 v hv')
  have hinj : Set.InjOn f (hfin.toFinset : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL L' hL' heq
    have hcard : (f L).card = 3 :=
      (G.mem_cliqueFinset_iff.mp (hf L (hmem L hL)).1).card_eq
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (f L).card)
    exact key L hL L' hL' u v huv hu hv (heq ▸ hu) (heq ▸ hv)
  refine farFromTriangleFree_of_disjoint_triangles (hfin.toFinset.image f) ?_ ?_ ?_
  · intro A hA
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hA
    exact (hf L (hmem L hL)).1
  · intro A hA A' hA' hne u hu v hv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hA'
    obtain ⟨L, hL, rfl⟩ := hA
    obtain ⟨L', hL', rfl⟩ := hA'
    by_contra huv
    exact hne (congrArg f (key L hL L' hL' u v huv hu.1 hv.1 hu.2 hv.2))
  · rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card _ hfin, Fintype.card_coe]
    push_cast
    exact hε

