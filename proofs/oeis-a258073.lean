import OMAStatements.S_oeis_a258073
import Mathlib

namespace OMA.ProofA258073

open OMA.S_oeis_a258073

-- Entry r gives a divisor for all exponents congruent to r modulo 36.
def smallDivisor (r : Fin 36) : ℕ :=
  [3,5,3,73,3,5,3,7,3,5,3,13,3,5,3,19,3,5,
    3,7,3,5,3,13,3,5,3,37,3,5,3,7,3,5,3,13].getD r.val 3

lemma certificate : ∀ r : Fin 36,
    1 < smallDivisor r ∧ smallDivisor r ≤ 73 ∧
      2^36 % smallDivisor r = 1 ∧ a r.val % smallDivisor r = 0 := by
  decide +kernel

lemma composite (n : ℕ) : ¬ (a n).Prime := by
  let r : Fin 36 := ⟨n%36, Nat.mod_lt _ (by decide)⟩
  let p := smallDivisor r
  obtain ⟨hp,hpupper,hperiod,hdiv⟩ := certificate r
  change 1 < p at hp
  change p ≤ 73 at hpupper
  change 2^36 % p = 1 at hperiod
  change a (n%36) % p = 0 at hdiv
  have hcycle : 2^36 ≡ 1 [MOD p] := by
    change 2^36 % p = 1 % p
    rw [hperiod, Nat.mod_eq_of_lt hp]
  have hrepr : 2^n = 2^(n%36) * (2^36)^(n/36) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hsmall : 2^n ≡ 2^(n%36) [MOD p] := by
    rw [hrepr]
    simpa only [one_pow, mul_one] using
      (Nat.ModEq.refl (2^(n%36))).mul (Nat.ModEq.pow (n/36) hcycle)
  have hcong : a n ≡ a (n%36) [MOD p] :=
    (Nat.ModEq.refl 1).add ((Nat.ModEq.refl 78557).mul hsmall)
  change a n % p = a (n%36) % p at hcong
  have hd : p ∣ a n := Nat.dvd_of_mod_eq_zero (hcong.trans hdiv)
  have hpown : ∀ k : ℕ, 1 ≤ 2^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hlarge : 78557 * 1 ≤ 78557 * 2^n := Nat.mul_le_mul_left _ (hpown n)
  have hproper : p < a n := by unfold a; omega
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega

end OMA.ProofA258073

open OMA.ProofA258073 in
theorem OMA.solution : type_of% @OMA.S_oeis_a258073.main := composite
