import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R4
-- Credit: @Jwolf52

/-!
# Few degenerate pairs: uniqueness of the last vertex, and rarity of the third

* `H1` (uniqueness): once the pair `v` and the first coordinate `w` of a partner are fixed, only
  boundedly many second coordinates `w'` overlap with `v` in more than `M` places. No degree
  condition enters: on a cubic it says that the fourth side of a closing quadrilateral is determined.
* `H2` (rarity): off a small set of pairs, only boundedly many `w` occur as first coordinate of an
  overlapping partner. This is where degree at least four matters.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- The last vertex of a closing family of quadrilaterals is determined up to bounded choice. -/
def H1 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun S u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∃ M : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ v ∈ (S ×ˢ S).filter (fun v => v.1 ≠ v.2), ∀ w ∈ S,
        (S.filter (fun w' => w ≠ w' ∧
          M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u (w, w'))).card)).card ≤ M

/-- Off few pairs, only boundedly many points are first coordinates of an overlapping partner. -/
def H2 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun S u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ (S ×ˢ S).filter (fun v => v.1 ≠ v.2) ∧
          (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ (S ×ˢ S).filter (fun v => v.1 ≠ v.2) \ Bad,
            (S.filter (fun w => ∃ w' ∈ S, w ≠ w' ∧ (w, w') ∉ Bad ∧
              M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u (w, w'))).card)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro uniq rare d η hη
  obtain ⟨M1, h1⟩ := uniq d
  obtain ⟨M2, N, h2⟩ := rare d η hη
  refine ⟨max (max M1 M2) (M2 * M1), N, fun n hn S hSn hcol F hF h4 hd hS => ?_⟩
  obtain ⟨Bad, hB, hBc, hw⟩ := h2 n hn S hSn hcol F hF h4 hd hS
  refine ⟨Bad, hB, hBc, fun v hv => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  have hvO := (Finset.mem_sdiff.1 hv).1
  have b1 := hw v hv
  have b2 := h1 S hcol F hF h4 hd hS v hvO
  refine le_trans (Finset.card_le_card (t := (S.filter (fun w => ∃ w' ∈ S, w ≠ w' ∧ (w, w') ∉ Bad ∧
      M2 < ((S ×ˢ S).filter (fun u =>
        (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧ z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
        (∃ z ∈ S, u.1 ≠ w ∧ u.2 ≠ w' ∧ z ≠ u.1 ∧ z ≠ w ∧ z ≠ u.2 ∧ z ≠ w' ∧
          line[ℝ, u.1, w] ≠ line[ℝ, u.2, w'] ∧ z ∈ line[ℝ, u.1, w] ∧ z ∈ line[ℝ, u.2, w']))).card)).biUnion
      fun w => (S.filter (fun w' => w ≠ w' ∧
        M1 < ((S ×ˢ S).filter (fun u =>
        (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧ z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
        (∃ z ∈ S, u.1 ≠ w ∧ u.2 ≠ w' ∧ z ≠ u.1 ∧ z ≠ w ∧ z ≠ u.2 ∧ z ≠ w' ∧
          line[ℝ, u.1, w] ≠ line[ℝ, u.2, w'] ∧ z ∈ line[ℝ, u.1, w] ∧ z ∈ line[ℝ, u.2, w']))).card)).image
        fun w' => (w, w')) ?_) ?_
  · rintro ⟨w, w'⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hO, hnB⟩ := Finset.mem_sdiff.1 hp1
    obtain ⟨hSS, hne⟩ := Finset.mem_filter.1 hO
    obtain ⟨hwS, hwS'⟩ := Finset.mem_product.1 hSS
    have g1 : M1 < _ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp2
    have g2 : M2 < _ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp2
    refine Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨hwS, w', hwS', hne, hnB, lt_of_lt_of_eq g2 (by congr!)⟩, ?_⟩
    exact Finset.mem_image.2 ⟨w', Finset.mem_filter.2 ⟨hwS', hne, lt_of_lt_of_eq g1 (by congr!)⟩, rfl⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ M1 fun w hw' => ?_).trans (Nat.mul_le_mul_right _ ((le_of_eq (by congr!)).trans b1))
    exact Finset.card_image_le.trans ((le_of_eq (by congr!)).trans (b2 w (Finset.mem_filter.1 hw').1))

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4
