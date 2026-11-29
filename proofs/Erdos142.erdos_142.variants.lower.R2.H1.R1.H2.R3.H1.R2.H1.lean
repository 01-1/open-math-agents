import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
import Mathlib

namespace Scratch43705H1

theorem h1 :
    ∀ (k N p : ℕ) (S : Finset ℕ), 2 ≤ k → 2 * N < p → S ⊆ Finset.Icc 1 N →
      (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun x : ℕ ↦ (x : ZMod p))) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  intro k N p S hk hp hS hAP
  rcases hAP with ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun i =>
    if hi : i < k then Classical.choose (Finset.mem_image.mp (hmem i hi)) else 0
  have hxS : ∀ i < k, x i ∈ S := fun i hi => by
    simp only [x, dif_pos hi]
    exact (Classical.choose_spec (Finset.mem_image.mp (hmem i hi))).1
  have hxEq : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d := fun i hi => by
    simp only [x, dif_pos hi]
    exact (Classical.choose_spec (Finset.mem_image.mp (hmem i hi))).2
  have hxB : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxS i hi))
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := hxEq 0 h0k
    have h1 := hxEq 1 h1k
    rw [heq] at h0
    rw [h0] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h1
    exact hd (by linear_combination -h1)
  have hstep : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - (x i : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) := by
    intro i hi1
    have hi : i < k := by omega
    have hz : ((((x (i + 1) : ℤ) - (x i : ℤ) - ((x 1 : ℤ) - (x 0 : ℤ))) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hxEq (i + 1) hi1, hxEq i hi, hxEq 1 h1k, hxEq 0 h0k]
      push_cast
      ring
    have hdvd : (p : ℤ) ∣ (x (i + 1) : ℤ) - (x i : ℤ) - ((x 1 : ℤ) - (x 0 : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    rcases hdvd with ⟨q, hq⟩
    have hb0 := hxB 0 h0k
    have hb1 := hxB 1 h1k
    have hbi := hxB i hi
    have hbi1 := hxB (i + 1) hi1
    have hlow : -(p : ℤ) < (p : ℤ) * q := by omega
    have hhigh : (p : ℤ) * q < (p : ℤ) := by omega
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hqle : q ≤ -1 := by omega
        have : (p : ℤ) * q ≤ (p : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hqle (by positivity)
        linarith
      · have hqge : (1 : ℤ) ≤ q := by omega
        have : (p : ℤ) * 1 ≤ (p : ℤ) * q :=
          mul_le_mul_of_nonneg_left hqge (by positivity)
        linarith
    rw [hq0, mul_zero] at hq
    omega
  have hlin : ∀ i < k, (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ m ih =>
      intro hm1
      have hih := ih (by omega)
      have hs := hstep m hm1
      push_cast
      linarith
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    have hxi : x 0 + i * (x 1 - x 0) = x i := by
      have hl := hlin i hi
      zify [hlt.le] at hl ⊢
      linarith
    rw [hxi]
    exact hxS i hi
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    have hj : k - 1 - i < k := by omega
    have hxi : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
      have hlast := hlin (k - 1) (by omega)
      have hrev := hlin (k - 1 - i) hj
      have hcast1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hcast2 : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
      rw [hcast1] at hlast
      rw [hcast2] at hrev
      zify [hgt.le]
      linarith
    rw [hxi]
    exact hxS (k - 1 - i) hj

end Scratch43705H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2.H1 := Scratch43705H1.h1
