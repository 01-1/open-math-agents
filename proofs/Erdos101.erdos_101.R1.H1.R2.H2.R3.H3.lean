import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib

/-!
# Proved Hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R1.H1.R2.H2.R3`
-/

-- Credit: @DPS0340

namespace Scratch101R1H1R2H2R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma sum_deg_eq_card {W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hone : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
  have h1 : ∀ p ∈ W, (B.filter (fun L => p ∈ L)).card =
      ∑ L ∈ B, if p ∈ L then 1 else 0 := fun p _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ L ∈ B, (∑ p ∈ W, if p ∈ L then 1 else 0) = 1 := fun L hL => by
    rw [← Finset.card_filter]
    exact hone L hL
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

private lemma shadow_card_eq_star_card {S W W3 : Finset ℝ²}
    (hdisj : Disjoint W W3) {B : Finset (AffineSubspace ℝ ℝ²)}
    (hfour : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (honeW : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1)
    {r₀ : ℝ²} (hr₀ : r₀ ∈ W3) :
    (W.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
      (B.filter (fun L => r₀ ∈ L)).card := by
  set Br := B.filter (fun L => r₀ ∈ L)
  set U := W.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)
  apply le_antisymm
  · have hexL : ∀ p ∈ U, ∃ L ∈ Br, p ∈ L := fun p hp => by
      obtain ⟨_, L, hLB, hrL, hpL⟩ := Finset.mem_filter.mp hp
      exact ⟨L, Finset.mem_filter.mpr ⟨hLB, hrL⟩, hpL⟩
    let h : ℝ² → AffineSubspace ℝ ℝ² := fun p =>
      if hp : p ∈ U then (hexL p hp).choose else ⊥
    have hmaps : (U : Set ℝ²).MapsTo h (Br : Set (AffineSubspace ℝ ℝ²)) := by
      intro p hp
      have hpU : p ∈ U := Finset.mem_coe.mp hp
      simp only [h, dif_pos hpU, Finset.mem_coe]
      exact (hexL p hpU).choose_spec.1
    have hinj : (U : Set ℝ²).InjOn h := by
      intro p1 hp1 p2 hp2 heq
      have hu1 : p1 ∈ U := Finset.mem_coe.mp hp1
      have hu2 : p2 ∈ U := Finset.mem_coe.mp hp2
      simp only [h, dif_pos hu1, dif_pos hu2] at heq
      set L := (hexL p1 hu1).choose
      have hLBr : L ∈ Br := (hexL p1 hu1).choose_spec.1
      have hLB : L ∈ B := (Finset.mem_filter.mp hLBr).1
      have hp1L : p1 ∈ L := (hexL p1 hu1).choose_spec.2
      have hp2L : p2 ∈ L := heq ▸ (hexL p2 hu2).choose_spec.2
      have hp1W : p1 ∈ W := (Finset.mem_filter.mp hu1).1
      have hp2W : p2 ∈ W := (Finset.mem_filter.mp hu2).1
      exact Finset.card_le_one.mp (honeW L hLB).le
        p1 (Finset.mem_filter.mpr ⟨hp1W, hp1L⟩) p2 (Finset.mem_filter.mpr ⟨hp2W, hp2L⟩)
    exact Finset.card_le_card_of_injOn h hmaps hinj
  · have hexP : ∀ L ∈ Br, ∃ p ∈ W, p ∈ L := fun L hL => by
      have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [honeW L hLB]; norm_num)
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if hL : L ∈ Br then (hexP L hL).choose else 0
    have gmaps : (Br : Set (AffineSubspace ℝ ℝ²)).MapsTo g (U : Set ℝ²) := by
      intro L hL
      have hLBr : L ∈ Br := Finset.mem_coe.mp hL
      obtain ⟨hLB, hrL⟩ := Finset.mem_filter.mp hLBr
      simp only [g, dif_pos hLBr, Finset.mem_coe, U, Finset.mem_filter]
      exact ⟨(hexP L hLBr).choose_spec.1, L, hLB, hrL, (hexP L hLBr).choose_spec.2⟩
    have ginj : (Br : Set (AffineSubspace ℝ ℝ²)).InjOn g := by
      intro L1 hL1 L2 hL2 heq
      have hb1 : L1 ∈ Br := Finset.mem_coe.mp hL1
      have hb2 : L2 ∈ Br := Finset.mem_coe.mp hL2
      simp only [g, dif_pos hb1, dif_pos hb2] at heq
      obtain ⟨hB1, hr1⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hB2, hr2⟩ := Finset.mem_filter.mp hb2
      set p := (hexP L1 hb1).choose
      have hpW : p ∈ W := (hexP L1 hb1).choose_spec.1
      have hp1 : p ∈ L1 := (hexP L1 hb1).choose_spec.2
      have hp2 : p ∈ L2 := heq ▸ (hexP L2 hb2).choose_spec.2
      have hpr : p ≠ r₀ := fun h => Finset.disjoint_left.mp hdisj hpW (h ▸ hr₀)
      exact line_eq_of_two_pts (hfour L1 hB1) (hfour L2 hB2) hpr hp1 hr1 hp2 hr2
    exact Finset.card_le_card_of_injOn g gmaps ginj

private lemma single_part_cherry {η : ℝ} (hη : 0 < η) {S W : Finset ℝ²} (hWS : W ⊆ S)
    {B : Finset (AffineSubspace ℝ ℝ²)} (hB : η * (S.card : ℝ) ^ 2 ≤ B.card)
    (hone : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : η ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hW_le : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hWS
  have hsum : ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast sum_deg_eq_card hone
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ))
    (fun p => ((B.filter (fun L => p ∈ L)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (η ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (η ^ 2 * (S.card : ℝ) ^ 3) = (η * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (B.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ ≤ (W.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hW_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_left hmul hSR_pos

theorem h3_cherry_energy_pair :
    ∀ η : ℝ, 0 < η →
      ∀ (S W1 W2 : Finset ℝ²),
        W1 ⊆ S → W2 ⊆ S →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          η * (S.card : ℝ) ^ 2 ≤ B.card →
          (∀ L ∈ B, (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1) →
          η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ∧
          η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 := by
  intro η hη S W1 W2 hW1 hW2 B hB h12
  exact ⟨single_part_cherry hη hW1 hB (fun L hL => (h12 L hL).1),
         single_part_cherry hη hW2 hB (fun L hL => (h12 L hL).2)⟩

end Scratch101R1H1R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H3 := Scratch101R1H1R2H2R3.h3_cherry_energy_pair
