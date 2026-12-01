import OMAStatements.S_mo_379558
import Mathlib

open OMA.S_mo_379558

private lemma eq_one_or_pow_two_eq_neg_one {F : Type*} [Field F] {x : F} :
    ∀ k : ℕ, x ^ (2 ^ k) = 1 → x = 1 ∨ ∃ m < k, x ^ (2 ^ m) = -1
  | 0, h => Or.inl (by simpa using h)
  | k + 1, h => by
    have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact h
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · rcases eq_one_or_pow_two_eq_neg_one k h1 with hx | ⟨m, hm, hxm⟩
      · exact Or.inl hx
      · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
    · exact Or.inr ⟨k, Nat.lt_succ_self k, hneg⟩

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hndvd a ha k r hN_eq _hr
  have : Fact N.Prime := ⟨hN⟩
  have ha0 : (a : ZMod N) ≠ 0 := by
    intro hzero
    exact hndvd a ha ((ZMod.natCast_eq_zero_iff a N).mp hzero)
  have hflt : (a : ZMod N) ^ (N - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hsub : N - 1 = r * 2 ^ k := by rw [hN_eq, Nat.add_sub_cancel_left, mul_comm]
  have hpow : ((a : ZMod N) ^ r) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, ← hsub]
    exact hflt
  rcases eq_one_or_pow_two_eq_neg_one k hpow with hx | ⟨m, hm, hxm⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    exact hx
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_eq_zero_iff_eq_neg, mul_comm (2 ^ m) r, pow_mul]
    exact hxm
