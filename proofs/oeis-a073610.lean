import OMAStatements.S_oeis_a073610
import Mathlib

namespace OMA.P_oeis_a073610

open OMA.S_oeis_a073610

theorem mem_iff (k p : ℕ) :
    (p < 2 * k + 1 ∧ Nat.Prime p ∧ Nat.Prime (2 * k + 1 - p)) ↔
      (Nat.Prime (2 * k - 1) ∧ (p = 2 ∨ p = 2 * k - 1)) := by
  constructor
  · rintro ⟨hlt, hp, hq⟩
    rcases hp.eq_two_or_odd with h2 | hodd
    · subst h2
      have e : 2 * k + 1 - 2 = 2 * k - 1 := by omega
      rw [e] at hq
      exact ⟨hq, Or.inl rfl⟩
    · rcases hq.eq_two_or_odd with h2 | hodd'
      · have e : p = 2 * k - 1 := by omega
        subst e
        exact ⟨hp, Or.inr rfl⟩
      · omega
  · rintro ⟨hq, h | h⟩
    · have := hq.two_le
      subst h
      have e : 2 * k + 1 - 2 = 2 * k - 1 := by omega
      rw [e]
      exact ⟨by omega, Nat.prime_two, hq⟩
    · have := hq.two_le
      subst h
      have e : 2 * k + 1 - (2 * k - 1) = 2 := by omega
      rw [e]
      exact ⟨by omega, hq, Nat.prime_two⟩

theorem main : ∀ k : ℕ, a (2 * k + 1) = if Nat.Prime (2 * k - 1) then 2 else 0 := by
  intro k
  unfold a
  by_cases hq : Nat.Prime (2 * k - 1)
  · rw [if_pos hq]
    have hset : (Finset.range (2 * k + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (2 * k + 1 - p)) = {2, 2 * k - 1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_iff]
      exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
    rw [hset]
    have := hq.two_le
    exact Finset.card_pair (by omega)
  · rw [if_neg hq]
    rw [Finset.card_eq_zero]
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    intro h
    exact hq ((mem_iff k p).1 h).1

end OMA.P_oeis_a073610

theorem OMA.solution : type_of% @OMA.S_oeis_a073610.main := OMA.P_oeis_a073610.main
