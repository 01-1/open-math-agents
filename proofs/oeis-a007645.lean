import OMAStatements.S_oeis_a007645
import Mathlib

/-! Except in characteristic three, the roots of x²+x+1 are exactly the elements
of order three. Thus the criterion is Lagrange's theorem and Cauchy's theorem. -/

private theorem orderCriterion {p : ℕ} (hp : p.Prime) :
    (∃ k : ℕ, p ∣ k^2+k+1) ↔ p % 3 = 0 ∨ p % 3 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨k,h⟩
    let x : ZMod p := k
    have hz : x^2+x+1=0 := by
      dsimp [x]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h
    have hx : x^3=1 := by linear_combination (x-1)*hz
    have h0 : x ≠ 0 := by
      intro e
      simp [e] at hz
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hx) with h1 | h3
    · rw [orderOf_eq_one_iff.mp h1] at hz
      have hz3 : (3 : ZMod p) = 0 := by linear_combination hz
      have hp3 := (ZMod.natCast_eq_zero_iff 3 p).mp hz3
      left
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3]
    · have hd := ZMod.orderOf_dvd_card_sub_one h0
      rw [h3] at hd
      right
      have := hp.two_le
      omega
  · rintro (h | h)
    · have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
      subst p
      exact ⟨1, by decide⟩
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units]
      have := hp.two_le
      omega
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
    have he : u^3=1 := hu ▸ pow_orderOf_eq_one u
    have hx : (u : ZMod p)^3=1 := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) he
    have h1 : (u : ZMod p) ≠ 1 := by
      intro e
      have : u=1 := Units.ext e
      simp [this] at hu
    have hprod : ((u : ZMod p)-1)*((u : ZMod p)^2+u+1)=0 := by linear_combination hx
    refine ⟨(u : ZMod p).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h1)

open OMA.S_oeis_a007645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007645.main := by
  intro p
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨k,hk⟩ := orderCriterion hp |>.mpr h
    by_cases hA : IsA002383 p
    · exact Or.inl hA
    · exact Or.inr ⟨⟨hp,k,hk⟩,hA⟩
  · rintro (⟨hp,k,rfl⟩ | ⟨⟨hp,k,hk⟩,-⟩)
    · exact ⟨hp,(orderCriterion hp).mp ⟨k,dvd_rfl⟩⟩
    · exact ⟨hp,(orderCriterion hp).mp ⟨k,hk⟩⟩
