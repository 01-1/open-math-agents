import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib.Combinatorics.Additive.Energy

/-! Shorter proof of the existing result by @futurum-dev, using Mathlib's energy bound. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro N A h
  have hE := Nat.pow_le_pow_left (Finset.le_card_add_mul_addEnergy A A) 2
  rw [Finset.addEnergy_eq_card_filter, ← Finset.image_add_product] at hE
  rcases Nat.eq_zero_or_pos A.card with hz | hp
  · simp [hz]
  · apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [hE, Nat.mul_le_mul_right
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2) h]
