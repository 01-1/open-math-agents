import OMAStatements.S_oeis_a227284
import Mathlib

open OMA.S_oeis_a227284

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by norm_num, 199, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra hlt
  push Not at hlt
  have g (q) (hq : q.Prime) (h9 : q ≤ 9) (D : ∀ a b : ZMod q, b ≠ 0 → ∃ i < q, a + i * b = 0) :
      q ∣ d ∨ p = q ∨ d ≤ q ∧ p ≤ q := by
    by_cases h : q ∣ d
    · exact Or.inl h
    obtain ⟨i, hi, e⟩ := D p d (by rwa [Ne, ZMod.natCast_eq_zero_iff])
    have := (hp i (by omega)).eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact e))
    have := hq.one_lt
    right
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · omega
    · have := Nat.le_mul_of_pos_left d h0; omega
  have := g 2 (by norm_num) (by norm_num) (by decide)
  have := g 3 (by norm_num) (by norm_num) (by decide)
  have := g 5 (by norm_num) (by norm_num) (by decide)
  have := g 7 (by norm_num) (by norm_num) (by decide)
  have := hp 0 (by norm_num); have := hp 1 (by norm_num); have := hp 2 (by norm_num)
  have := hp 3 (by norm_num); have := hp 4 (by norm_num); have := hp 5 (by norm_num)
  have := hp 6 (by norm_num); have := hp 7 (by norm_num); have := hp 8 (by norm_num)
  rcases Nat.lt_or_ge 9 d with hdk | hdk
  · rcases (show p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl | rfl | rfl | rfl <;>
      interval_cases d <;> first | omega | norm_num at *
  · have : p ≤ 9 := by omega
    interval_cases p <;> interval_cases d <;> first | omega | norm_num at *
