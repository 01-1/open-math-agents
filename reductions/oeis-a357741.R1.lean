import OMAStatements.S_oeis_a357741

-- Credit: @DanielZagaynov

/-!
Lucas A. Brown reported the seventeen terms below 8,040,423,200,947 in OEIS
A357741. The finite range in H2 ends earlier, at a convenient overlap with
the estimates for the semiprime counting function in H1.

For a product of two primes, any factorization with both factors greater than
one has two prime factors. Thus if a semiprime in the upper range were
divisible by its rank, the quotient would be a prime strictly between 7 and 11.
-/

namespace OMA.R_oeis_a357741_R1

open OMA.S_oeis_a357741

private theorem primes_of_factorization {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : a * b = p * q) : b.Prime := by
  have divides : p ∣ a * b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp divides with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htq : t * b = q := mul_left_cancel₀ hp.ne_zero (by simpa [ht, mul_assoc] using h)
    have bd : b ∣ q := ⟨t, by rw [← htq, mul_comm]⟩
    have beq := (hq.eq_one_or_self_of_dvd b bd).resolve_left (by omega)
    simpa only [beq] using hq
  · have hfac : p * (a * t) = p * q := by calc
      p * (a * t) = a * (p * t) := by ac_rfl
      _ = p * q := by simpa [ht] using h
    have htq := mul_left_cancel₀ hp.ne_zero hfac
    have aeq := (hq.eq_one_or_self_of_dvd a ⟨t, htq.symm⟩).resolve_left (by omega)
    have beq : b = p := mul_left_cancel₀ hq.ne_zero (by simpa [aeq, mul_comm] using h)
    simpa only [beq] using hp

private theorem excludes_upper_range {x : ℕ} (large : 10 ^ 12 ≤ x) (hs : IsSemiprime x)
    (bounds : 7 * semiprimeIndex x < x ∧ x < 11 * semiprimeIndex x) : ¬semiprimeIndex x ∣ x := by
  rintro ⟨b, hb⟩
  obtain ⟨p, q, hp, hq, heq⟩ := hs
  let a := semiprimeIndex x
  change x = a * b at hb
  change 7 * a < x ∧ x < 11 * a at bounds
  have ha : 1 < a := by omega
  have seven : 7 < b := by
    by_contra! hh
    have bound := Nat.mul_le_mul_left a hh
    rw [mul_comm a 7] at bound
    omega
  have eleven : b < 11 := by
    by_contra! hh
    have bound := Nat.mul_le_mul_left a hh
    rw [mul_comm a 11] at bound
    omega
  have prime := primes_of_factorization hp hq ha (by omega : 1 < b) (hb.symm.trans heq)
  interval_cases b <;> norm_num at prime

def H1 : Prop :=
  ∀ x : ℕ, 10 ^ 12 ≤ x → x ≤ 10 ^ 17 →
    7 * semiprimeIndex x < x ∧ x < 11 * semiprimeIndex x

def H2 : Prop :=
  ∀ x : ℕ, x ≤ 10 ^ 12 → IsSemiprime x → semiprimeIndex x ∣ x →
    x ∈ ({4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357741.main := by
  intro analytic finiteCheck
  let listed : Finset ℕ :=
    {4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529}
  have sub : {x : ℕ | x ∈ S ∧ x ≤ 10 ^ 17} ⊆ (listed : Set ℕ) := by
    intro x hx
    obtain ⟨⟨hs, hd⟩, hmax⟩ := hx
    by_cases hsmall : x ≤ 10 ^ 12
    · exact finiteCheck x hsmall hs hd
    · exact (excludes_upper_range (by omega) hs (analytic x (by omega) hmax) hd).elim
  exact (Set.ncard_le_ncard sub listed.finite_toSet).trans (by rw [Set.ncard_coe_finset]; decide)

end OMA.R_oeis_a357741_R1
