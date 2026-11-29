import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2

/-!
# Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H1

Count the ordered witness tuples (v, x, p, b, q, y) of a clash triple `{v, x, y}`:

* `v, x ∈ T`: |T|² choices.
* `p` on the line through `v` and `x`: at most 4, since there are no five collinear points.
* an anchor `b ∈ W p`: at most 4.
* `q` with `b ∈ W q`, so `q` lies on a line through `b` and another anchor: at most `4 |B|`.
* `y` on the line through `v` and `q`: at most 4.

So there are at most `256 |B| |T|^2` clash triples.
-/

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2
-- Credit: @SulkBash

namespace Erdos101Clash

open EuclideanGeometry Finset
open scoped Classical

/-- With no five collinear points, a line carries at most four points of `T`. -/
theorem line_card {T : Finset ℝ²} (hcap : NonCollinearFor 5 (T : Set ℝ²)) (u w : ℝ²) :
    (T.filter (fun z => z ∈ line[ℝ, u, w])).card ≤ 4 := by
  by_contra! h
  obtain ⟨S, hS, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun z => z ∈ line[ℝ, u, w])).card by omega)
  apply hcap (S : Set ℝ²) (Finset.coe_subset.mpr (hS.trans (Finset.filter_subset ..)))
    S.finite_toSet (by simpa using hsize)
  have hcol : Collinear ℝ (line[ℝ, u, w] : Set ℝ²) := by
    unfold Collinear
    rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact collinear_pair ℝ u w
  exact hcol.subset (fun z hz => (Finset.mem_filter.mp (hS hz)).2)

theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (c : ℕ) (h : ∀ i ∈ s, (f i).card ≤ c) : (s.biUnion f).card ≤ s.card * c := by
  refine (card_biUnion_le).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => (f i).card) c h
  simpa [smul_eq_mul] using this

theorem card_four_le (a b c d : ℝ²) : ({a, b, c, d} : Finset ℝ²).card ≤ 4 := by
  refine (card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  simp

theorem clash_bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (hW : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) :
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
        ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
          p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q))).card ≤
      256 * B.card * T.card ^ 2 := by
  set L : ℝ² → ℝ² → Finset ℝ² := fun u w => T.filter (fun z => z ∈ line[ℝ, u, w]) with hL
  have hLc : ∀ u w, (L u w).card ≤ 4 := fun u w => line_card hcap u w
  set Q : ℝ² → Finset ℝ² := fun b => (B.erase b).biUnion (fun z => L b z) with hQ
  have hQc : ∀ b, (Q b).card ≤ B.card * 4 := fun b =>
    (card_biUnion_le_mul _ _ 4 (fun z _ => hLc b z)).trans
      (Nat.mul_le_mul_right 4 (card_erase_le))
  set S : Finset (Finset ℝ²) := T.biUnion fun v => (T.erase v).biUnion fun x =>
    ((L v x).filter (fun p => p ∉ B)).biUnion fun p => (W p).biUnion fun b =>
      (Q b).biUnion fun q => (L v q).image fun y => ({v, x, y} : Finset ℝ²) with hS
  have hsub : (T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
        ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
          p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)) ⊆ S := by
    intro s hs
    obtain ⟨hs3, v, hv, x, hx, y, hy, rfl, p, hp, q, hq, hvp, hvq, hpq, hpL, hqL, hnd⟩ :=
      mem_filter.mp hs
    have h3 : ({v, x, y} : Finset ℝ²).card = 3 := (mem_powersetCard.mp hs3).2
    have hvx : v ≠ x := by
      rintro rfl
      have : ({v, v, y} : Finset ℝ²).card ≤ 2 := by
        rw [insert_eq_of_mem (mem_insert_self v {y})]; exact card_le_two
      omega
    obtain ⟨hpT, hpB⟩ := mem_sdiff.mp hp
    obtain ⟨hqT, hqB⟩ := mem_sdiff.mp hq
    obtain ⟨b, hbp, hbq⟩ := not_disjoint_iff.mp hnd
    obtain ⟨a', ha', b', hb', c', hc', d', hd', hWq, hab', hcd', -, hq1, hq2⟩ := hW q hq
    have hqQ : q ∈ Q b := by
      rw [hWq] at hbq
      simp only [mem_insert, mem_singleton] at hbq
      simp only [hQ, mem_biUnion, mem_erase, hL, mem_filter]
      rcases hbq with rfl | rfl | rfl | rfl
      · exact ⟨b', ⟨fun h => hab' h.symm, hb'⟩, hqT, hq1⟩
      · exact ⟨a', ⟨hab', ha'⟩, hqT, by rw [Set.pair_comm]; exact hq1⟩
      · exact ⟨d', ⟨fun h => hcd' h.symm, hd'⟩, hqT, hq2⟩
      · exact ⟨c', ⟨hcd', hc'⟩, hqT, by rw [Set.pair_comm]; exact hq2⟩
    have hyL : y ∈ L v q := by
      simp only [hL, mem_filter]
      refine ⟨hy, ?_⟩
      rw [affineSpan_pair_eq_of_right_mem_of_ne hqL (Ne.symm hvq)]
      exact right_mem_affineSpan_pair ℝ v y
    simp only [hS, mem_biUnion, mem_image]
    exact ⟨v, hv, x, mem_erase.mpr ⟨Ne.symm hvx, hx⟩, p,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hpT, hpL⟩, hpB⟩, b, hbp, q, hqQ, y, hyL, rfl⟩
  refine (card_le_card hsub).trans ?_
  -- bound the size of `S`
  have hb5 : ∀ v, ∀ q, ((L v q).image fun y => ({v, q, y} : Finset ℝ²)).card ≤ 4 :=
    fun v q => card_image_le.trans (hLc v q)
  have step5 : ∀ v x, ∀ b, ((Q b).biUnion fun q => (L v q).image fun y =>
      ({v, x, y} : Finset ℝ²)).card ≤ 16 * B.card := by
    intro v x b
    refine (card_biUnion_le_mul _ _ 4 (fun q _ => card_image_le.trans (hLc v q))).trans ?_
    have := hQc b
    nlinarith
  have step4 : ∀ v x, ∀ p ∈ (L v x).filter (fun p => p ∉ B), ((W p).biUnion fun b =>
      (Q b).biUnion fun q => (L v q).image fun y => ({v, x, y} : Finset ℝ²)).card ≤
      64 * B.card := by
    intro v x p hp
    obtain ⟨hpL, hpB⟩ := mem_filter.mp hp
    have hpT : p ∈ T := (mem_filter.mp hpL).1
    obtain ⟨a, -, b, -, c, -, d, -, hWp, -⟩ := hW p (mem_sdiff.mpr ⟨hpT, hpB⟩)
    have hWc : (W p).card ≤ 4 := hWp ▸ card_four_le a b c d
    refine (card_biUnion_le_mul _ _ (16 * B.card) (fun b _ => step5 v x b)).trans ?_
    nlinarith
  have step3 : ∀ v x, (((L v x).filter (fun p => p ∉ B)).biUnion fun p => (W p).biUnion fun b =>
      (Q b).biUnion fun q => (L v q).image fun y => ({v, x, y} : Finset ℝ²)).card ≤
      256 * B.card := by
    intro v x
    refine (card_biUnion_le_mul _ _ (64 * B.card) (step4 v x)).trans ?_
    have := (card_filter_le (L v x) (fun p => p ∉ B)).trans (hLc v x)
    nlinarith
  have step2 : ∀ v, ((T.erase v).biUnion fun x =>
      ((L v x).filter (fun p => p ∉ B)).biUnion fun p => (W p).biUnion fun b =>
      (Q b).biUnion fun q => (L v q).image fun y => ({v, x, y} : Finset ℝ²)).card ≤
      T.card * (256 * B.card) := by
    intro v
    refine (card_biUnion_le_mul _ _ (256 * B.card) (fun x _ => step3 v x)).trans ?_
    exact Nat.mul_le_mul_right _ card_erase_le
  refine (card_biUnion_le_mul _ _ (T.card * (256 * B.card)) (fun v _ => step2 v)).trans ?_
  apply le_of_eq
  ring

end Erdos101Clash

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.H1 := by
  intro T B W hcap hW
  exact Erdos101Clash.clash_bound T B W hcap hW
