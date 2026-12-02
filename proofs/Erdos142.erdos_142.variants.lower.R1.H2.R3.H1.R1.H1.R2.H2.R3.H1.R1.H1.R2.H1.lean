import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2
import Mathlib

open scoped BigOperators Pointwise

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2.H1 := by
  intro A r hA h
  let pairs := A ×ˢ A
  let addPair : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let sums := pairs.image addPair
  let frequency (s : ℕ) := (pairs.filter fun p => addPair p = s).card
  change sums.card ^ 2 ≤ r * A.card ^ 2 at h
  change ∃ s : ℕ, A.card ^ 2 ≤ r * frequency s ^ 2
  have hn : sums.Nonempty := (hA.product hA).image addPair
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image sums frequency hn
  have htotal : A.card ^ 2 = ∑ t ∈ sums, frequency t := by
    simpa only [pairs, Finset.card_product, pow_two] using
      (Finset.card_eq_sum_card_image addPair pairs)
  have hbound : A.card ^ 2 ≤ sums.card * frequency s := by
    rw [htotal]
    calc
      (∑ t ∈ sums, frequency t) ≤ ∑ _t ∈ sums, frequency s :=
        Finset.sum_le_sum hmax
      _ = sums.card * frequency s := by simp
  have hcancel : sums.card ≤ r * frequency s := by
    apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr hn)
    calc
      sums.card * sums.card = sums.card ^ 2 := (pow_two _).symm
      _ ≤ r * A.card ^ 2 := h
      _ ≤ r * (sums.card * frequency s) := Nat.mul_le_mul_left r hbound
      _ = sums.card * (r * frequency s) := by ac_rfl
  refine ⟨s, hbound.trans ?_⟩
  simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_right (frequency s) hcancel
