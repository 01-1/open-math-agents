import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R2.H2.R1.H1`

Any family `B` of four-point lines of `S` contains at most `|S| / 4` vertical lines,
because distinct vertical lines are pairwise disjoint on `S` and each contains four
points of `S`. For `|S| ≥ Nat.ceil (1 / (2 * η)) + 1`, removing vertical lines leaves
at least `(η / 2) * |S|^2` non-vertical lines.
-/

namespace Erdos101R1H1R2H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

private lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma vertical_four_lines_le {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card := by
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hdisj : (Bv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁B, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂B, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      rw [← line_eq_of_four (hB L₁ hL₁B) hp₁ hq₁ hpq₁]
      exact vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      rw [← line_eq_of_four (hB L₂ hL₂B) hp₂ hq₂ hpq₂]
      exact vertical_line_eq hpq₂ h0₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 = p₁ 0 := by
      have : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 0 = p₂ 0 := by
      have : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hcard4 : ∀ L ∈ Bv, (S.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R1.four_points (hB L (Finset.mem_filter.mp hL).1)
  have hsub : Bv.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc 4 * Bv.card = ∑ _L ∈ Bv, 4 := by simp [mul_comm]
    _ = ∑ L ∈ Bv, (S.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Bv.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

end Erdos101R1H1R2H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨max 1 (Nat.ceil (1 / (2 * η)) + 1), ?_⟩
  intro S W0 W1 W2 W3 hN _ _ _ _ _ _ _ _ _ _ _ B hB hBr
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Bnv := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hBsub : B ⊆ Bv ∪ Bnv := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard_le : B.card ≤ Bv.card + Bnv.card :=
    (Finset.card_le_card hBsub).trans (Finset.card_union_le Bv Bnv)
  have hcard_R : (B.card : ℝ) ≤ (Bv.card : ℝ) + (Bnv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_R : 4 * (Bv.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Erdos101R1H1R2H2R1H1.vertical_four_lines_le (fun L hL => (hBr L hL).1)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < S.card by omega)
  have hS_gt : 1 / (2 * η) ≤ (S.card : ℝ) := by
    have hc : 1 / (2 * η) ≤ (Nat.ceil (1 / (2 * η)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / (2 * η)) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (S.card : ℝ) / 4 ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : 1 ≤ 2 * η * (S.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hS_gt
      linarith
    nlinarith
  refine ⟨Bnv, Finset.filter_subset _ B, by linarith, fun L hL => (Finset.mem_filter.mp hL).2⟩
