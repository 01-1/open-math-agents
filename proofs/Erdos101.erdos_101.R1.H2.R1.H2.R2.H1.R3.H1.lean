import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3

/-!
# Incidence-cover bound for the three point sets
-/

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R3
-- Credit: @stoyanov-x
-- H1 := ∀ X Y Z : Finset ℝ², ∀ B : Finset (AffineSubspace ℝ ℝ²),     (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,       x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →     B.card ≤ ∑ x ∈ X, (B.filter (fun L => x ∈ L)).card ∧     B.card ≤ ∑ y ∈ Y, (B.filter (fun L => y ∈ L)).card ∧     B.card ≤ ∑ z ∈ Z, (B.filter (fun L => z ∈ L)).card

open EuclideanGeometry

namespace Erdos101IncidenceCover

open scoped Classical

lemma cover_card_le_sum {P : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hcover : ∀ L ∈ B, ∃ p ∈ P, p ∈ L) :
    B.card ≤ ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card := by
  calc
    B.card ≤ (P.biUnion fun p => B.filter (fun L => p ∈ L)).card := by
      refine Finset.card_le_card ?_
      intro L hL
      obtain ⟨p, hpP, hpL⟩ := hcover L hL
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
    _ ≤ ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H1 := by
  intro X Y Z B hB
  have hxline : ∀ L ∈ B, ∃ x ∈ X, x ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, _, z, _, hxy, _, _, hline, _⟩ := hB L hL
    refine ⟨x, hx, ?_⟩
    rw [← hline]
    exact left_mem_affineSpan_pair ℝ x y
  have hyline : ∀ L ∈ B, ∃ y ∈ Y, y ∈ L := by
    intro L hL
    obtain ⟨x, _, y, hy, z, _, hxy, _, _, hline, _⟩ := hB L hL
    refine ⟨y, hy, ?_⟩
    rw [← hline]
    exact right_mem_affineSpan_pair ℝ x y
  have hzline : ∀ L ∈ B, ∃ z ∈ Z, z ∈ L := by
    intro L hL
    obtain ⟨_, _, _, _, z, hz, _, _, _, _, hzL⟩ := hB L hL
    exact ⟨z, hz, hzL⟩
  exact ⟨cover_card_le_sum hxline, cover_card_le_sum hyline, cover_card_le_sum hzline⟩

end Erdos101IncidenceCover

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H1 :=
  Erdos101IncidenceCover.h1

