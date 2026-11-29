import OMAStatements.S_oeis_a051222
import Mathlib

namespace OMA.S_oeis_a051222

lemma b4 : (bernoulli 4).den = 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  decide +kernel

lemma rhs4 : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 5 ≤ q →
    2 ∣ (p + q ^ 4) → Nat.Prime ((p + q ^ 4) / 2) → p % 12 = 1 := by
  intro p q hp hq hq5 h2 hr
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (by omega))
    omega
  have hQ : q ^ 4 % 24 = 1 := by
    have : q % 24 = 1 ∨ q % 24 = 5 ∨ q % 24 = 7 ∨ q % 24 = 11 ∨ q % 24 = 13 ∨ q % 24 = 17 ∨
        q % 24 = 19 ∨ q % 24 = 23 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [Nat.pow_mod, h]
  have hQ5 : 625 ≤ q ^ 4 := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ q ^ 4 := Nat.pow_le_pow_left hq5 4
  generalize q ^ 4 = Q at *
  obtain ⟨r, hr'⟩ : ∃ r, r = (p + Q) / 2 := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hs : p + Q = 2 * r := by omega
  have hr2 : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · omega
    · exact h
  have hr3 : r % 3 ≠ 0 := by
    intro h
    have := (hr.eq_one_or_self_of_dvd 3 (by omega))
    omega
  have hp3 : p % 3 ≠ 0 ∨ p = 3 := by
    by_cases h : p % 3 = 0
    · right
      have := (hp.eq_one_or_self_of_dvd 3 (by omega))
      omega
    · left; exact h
  rcases hp3 with h | h
  · have h6 : r % 6 = 1 ∨ r % 6 = 5 := by omega
    have hp2 : p % 2 = 1 := by omega
    rcases h6 with h6 | h6 <;> omega
  · subst h; omega

end OMA.S_oeis_a051222

open OMA.S_oeis_a051222 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051222.main) := by
  intro h
  have := (h 4).mpr rhs4
  rw [b4] at this
  omega
