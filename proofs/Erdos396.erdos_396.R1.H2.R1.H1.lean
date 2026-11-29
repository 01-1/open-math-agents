import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

/-! The same length-seventeen witness, with the exponents computed from its product. -/

-- Certificate by @Genbox, using Justin Dehorty's k = 16 witness.

open Finset

private def witness : ℕ := 20021368432952099

private def primes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 31,
  37, 41, 43, 47, 53, 59, 61, 67, 71, 101,
  107, 113, 137, 149, 151, 167, 311, 367, 379, 389,
  439, 449, 467, 1117, 1693, 1741, 1873, 2531, 2707, 3203,
  4973, 5081, 5273, 8209, 8297, 8521, 9199, 10663, 17959, 19433,
  23669, 34421, 35099, 40423, 51241, 83921, 101833, 116747, 182107, 233837,
  264827, 276343, 286553, 288199, 1214047, 1953233, 5478881, 16614043, 18334271, 20283077,
  28476247, 43049581, 111998779, 171687979}

private def exponent (p : ℕ) := padicValNat p (witness.descFactorial 17)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem primesPrime : ∀ p ∈ primes, p.Prime := by
  norm_num [primes]

set_option maxHeartbeats 2000000 in
private theorem carriesEnough : ∀ p ∈ primes, Nat.log p (witness + witness) < 58 ∧
    exponent p ≤ ((Ico 1 58).filter fun i => p ^ i ≤ witness % p ^ i + witness % p ^ i).card := by
  decide +kernel

private theorem factorProduct : witness.descFactorial 17 = ∏ p ∈ primes, p ^ exponent p := by
  decide +kernel

private theorem witnessDivides : witness.descFactorial 17 ∣ witness.centralBinom := by
  rw [factorProduct, ← lcm_eq_prod (f := fun p => p ^ exponent p)]
  · apply Finset.lcm_dvd
    intro p hp
    have hprime := primesPrime p hp
    obtain ⟨hlog, hcarry⟩ := carriesEnough p hp
    apply (hprime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
    rwa [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hprime hlog]
  · intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (primesPrime p hp) (primesPrime q hq)).mpr hne)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H1 := by
  intro k _ hk
  exact ⟨witness, (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (by omega))).trans witnessDivides⟩
