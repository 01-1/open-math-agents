import OMAStatements.S_oeis_a390112
import Mathlib

-- Problem: A390112: least exponent b >= 2 such that the alternating sum of the three-digit blocks of n^b is n.
-- Upstream: formal-conjectures statements/oeis-a390112.lean:0 (declaration OMA.S_oeis_a390112.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A disproof, at `n = 10000`. It is not a power of 1000, and every power of it is a power of 1000
times 1, 10 or 100. So in base 1000 it has a single nonzero digit, which is 1, 10 or 100, and the
absolute alternating sum of its blocks is at most 100.
-/

namespace BlockSumProof

open OMA.S_oeis_a390112

/-- Leading zero blocks do not change the absolute alternating sum. -/
lemma alt_zeros (q : ℕ) (l : List ℕ) :
    (alternating (List.replicate q 0 ++ l)).natAbs = (alternating l).natAbs := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [alternating]
    simpa using ih

/-- Every power of 10000 is a power of 1000 times 1, 10 or 100. -/
lemma shape (b : ℕ) :
    ∃ q c : ℕ, (c = 1 ∨ c = 10 ∨ c = 100) ∧ 10000 ^ b = 1000 ^ q * c := by
  induction b with
  | zero => exact ⟨0, 1, Or.inl rfl, by norm_num⟩
  | succ b ih =>
    obtain ⟨q, c, hc, h⟩ := ih
    rcases hc with rfl | rfl | rfl
    · exact ⟨q + 1, 10, Or.inr (Or.inl rfl), by rw [pow_succ, h]; ring⟩
    · exact ⟨q + 1, 100, Or.inr (Or.inr rfl), by rw [pow_succ, h]; ring⟩
    · exact ⟨q + 2, 1, Or.inl rfl, by rw [pow_succ, h]; ring⟩

lemma key (b : ℕ) : blockSum (10000 ^ b) ≤ 100 := by
  obtain ⟨q, c, hc, h⟩ := shape b
  have hpos : 0 < c := by rcases hc with rfl | rfl | rfl <;> norm_num
  have hlt : c < 1000 := by rcases hc with rfl | rfl | rfl <;> norm_num
  rw [blockSum, h, Nat.digits_base_pow_mul (by norm_num) hpos, alt_zeros,
    Nat.digits_of_lt 1000 c hpos.ne' hlt]
  simp only [alternating]
  rcases hc with rfl | rfl | rfl <;> norm_num

end BlockSumProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390112.main) := by
  intro H
  obtain ⟨b, -, hb⟩ := H 10000 (by
    intro k hk h
    have h2 : k = 1 ∨ 2 ≤ k := by omega
    rcases h2 with rfl | h2
    · norm_num at h
    · have h3 := Nat.pow_le_pow_right (show 0 < 1000 by norm_num) h2
      rw [← h] at h3
      norm_num at h3)
  have := BlockSumProof.key b
  omega
