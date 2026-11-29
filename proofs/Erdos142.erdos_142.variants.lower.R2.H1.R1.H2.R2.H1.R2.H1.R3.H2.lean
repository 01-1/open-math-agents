import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R3
-- Credit: @futurum-dev

/-! Cauchy-Schwarz for the additive energy. With r(s) the number of pairs of A x A with sum s and S the
sumset, |A|^2 is the sum of r over S and the energy E is the sum of r^2 over S, so |A|^4 <= |S| E.
Squaring and using |S|^2 <= N |A| gives |A|^8 <= N |A| E^2. -/

namespace OMA142Energy

theorem main (N : ℕ) (A : Finset ℕ)
    (h : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card) :
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 := by
  have h1 : (A ×ˢ A).card = ∑ s ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have h2 : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
      = ∑ s ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.1 + q.1.2)
      (t := (A ×ˢ A).image (fun p => p.1 + p.2))
      (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)]
    apply Finset.sum_congr rfl
    intro s _
    rw [pow_two, ← Finset.card_product]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, ⟨h2, by omega⟩⟩
    · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩
  have h3 := sq_sum_le_card_mul_sum_sq (s := (A ×ˢ A).image (fun p => p.1 + p.2))
    (f := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card)
  rw [← h1, ← h2, Finset.card_product] at h3
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp
  · apply Nat.le_of_mul_le_mul_left _ hpos
    calc A.card * A.card ^ 7 = ((A.card * A.card) ^ 2) ^ 2 := by ring
      _ ≤ (((A ×ˢ A).image (fun p => p.1 + p.2)).card *
            (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card) ^ 2 :=
          Nat.pow_le_pow_left h3 2
      _ = ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 *
            (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 := by
          ring
      _ ≤ (N * A.card) *
            (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 :=
          Nat.mul_le_mul_right _ h
      _ = A.card * (N *
            (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2) := by
          ring

end OMA142Energy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 :=
  fun N A h => OMA142Energy.main N A h
