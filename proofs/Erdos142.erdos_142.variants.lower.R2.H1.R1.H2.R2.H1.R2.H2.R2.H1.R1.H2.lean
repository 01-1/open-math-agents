import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1
import Mathlib

/-!
# Small sumset forces large additive energy

Step H2 of reduction R2.H1.R1.H2.R2.H1.R2.H2.R2.H1.R1 of Erdős 142 (reduction by @pmcao): for a
finite set A of naturals with |A + A|^2 ≤ |A|^3, the number E of quadruples (a, b, c, d) in A
with a + b = c + d satisfies |A|^5 ≤ E^2.

Proof. By Cauchy–Schwarz |A|^4 ≤ |A + A| · E; this is Mathlib's
`Finset.le_card_add_mul_addEnergy`, after matching Mathlib's additive energy (quadruples with
a + c = b + d) with the count in the statement by swapping the two middle coordinates.
Squaring, |A|^8 ≤ |A + A|^2 E^2 ≤ |A|^3 E^2, and |A|^3 cancels when A is nonempty.
-/

namespace OMAEnergy

open Finset
open scoped Pointwise

/-- Cauchy–Schwarz: a set with small sumset has large additive energy. -/
theorem energy (A : Finset ℕ)
    (h : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ A.card ^ 3) :
    A.card ^ 5 ≤
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 := by
  classical
  have hS : (A ×ˢ A).image (fun p => p.1 + p.2) = A + A := Finset.image_add_product
  have hEn : Finset.addEnergy A A
      = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    unfold Finset.addEnergy
    apply Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
      simp only [mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ hab
      simp only [Prod.mk.injEq] at hab ⊢
      tauto
    · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ hq
      simp only [mem_filter, mem_product] at hq
      refine ⟨((a, b), (c, d)), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
  have hCS := Finset.le_card_add_mul_addEnergy A A
  rw [hEn, ← hS] at hCS
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = A.card := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ((A ×ˢ A).image (fun p => p.1 + p.2)).card := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := ⟨_, rfl⟩
  rw [← ha, ← hs] at h
  rw [← ha, ← hs, ← hE] at hCS
  rw [← ha, ← hE]
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · rw [h0]
    simp
  · have h1 : (a ^ 2 * a ^ 2) ^ 2 ≤ (s * E) ^ 2 := Nat.pow_le_pow_left hCS 2
    have h2 : a ^ 3 * a ^ 5 ≤ a ^ 3 * E ^ 2 := by
      calc a ^ 3 * a ^ 5 = (a ^ 2 * a ^ 2) ^ 2 := by ring
        _ ≤ (s * E) ^ 2 := h1
        _ = s ^ 2 * E ^ 2 := by ring
        _ ≤ a ^ 3 * E ^ 2 := Nat.mul_le_mul_right _ h
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos hpos 3)

end OMAEnergy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H2 :=
  fun A h => OMAEnergy.energy A h
