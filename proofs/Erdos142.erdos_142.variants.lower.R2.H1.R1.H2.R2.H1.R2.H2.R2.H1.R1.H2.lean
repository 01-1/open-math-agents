import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1

/-!
Small sumset forces large additive energy.
Original proof: @rgoldman73-dev, PR #49991; parent reduction: @pmcao.
Use Mathlib's exact quadruple-count identity and Cauchy–Schwarz inequality,
then square and cancel the positive factor |A|³.
-/

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H2 := by
  intro A h
  have hCS := Finset.le_card_add_mul_addEnergy A A
  rw [Finset.addEnergy_eq_card_filter, ← Finset.image_add_product] at hCS
  generalize A.card = a at *
  generalize ((A ×ˢ A).image (fun p => p.1 + p.2)).card = s at *
  generalize (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card = E at *
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · simp [h0]
  · have hbound : a ^ 3 * a ^ 5 ≤ a ^ 3 * E ^ 2 := by
      calc a ^ 3 * a ^ 5 = (a ^ 2 * a ^ 2) ^ 2 := by ring
        _ ≤ (s * E) ^ 2 := Nat.pow_le_pow_left hCS 2
        _ = s ^ 2 * E ^ 2 := by ring
        _ ≤ a ^ 3 * E ^ 2 := Nat.mul_le_mul_right _ h
    exact Nat.le_of_mul_le_mul_left hbound (pow_pos hpos 3)
