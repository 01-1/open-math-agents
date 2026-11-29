import OMAStatements.S_oeis_a306686
import Mathlib

/-!
# A306686: the next expomorphic number in base 9

For `n ≥ 1`, `9 ^ (10 ^ n) ≡ 1` modulo `10 ^ (n + 1)` (induction on `n`: the case `n = 1` is
`9 ^ 10 = 3486784401`, and if `x = 1 + 10 ^ (n + 1) c` then `x ^ 10 - 1` is a multiple of
`10 ^ (n + 2)` by the binomial formula).

Let `k < 10 ^ n` with `9 ^ k ≡ k` modulo `10 ^ n`, and let `k'` be the residue of `9 ^ k`
modulo `10 ^ (n + 1)`. Then `k' ≡ k` modulo `10 ^ n`, so `k' = k + 10 ^ n t`, and
`9 ^ k' = 9 ^ k (9 ^ (10 ^ n)) ^ t ≡ 9 ^ k ≡ k'` modulo `10 ^ (n + 1)`.
-/

open OMA.S_oeis_a306686

theorem OMA.lift306686 : ∀ n : ℕ, 1 ≤ n → (10 : ℤ) ^ (n + 1) ∣ 9 ^ (10 ^ n) - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨c, hc⟩ := ih
    have hx : (9 : ℤ) ^ (10 ^ n) = 1 + 10 ^ (n + 1) * c := by linarith
    have e : (9 : ℤ) ^ (10 ^ (n + 1)) = ((9 : ℤ) ^ (10 ^ n)) ^ 10 := by
      rw [← pow_mul, pow_succ]
    rw [e, hx]
    refine ⟨c * (1 + 10 ^ n * c * (45 + 120 * (10 ^ (n + 1) * c) + 210 * (10 ^ (n + 1) * c) ^ 2
      + 252 * (10 ^ (n + 1) * c) ^ 3 + 210 * (10 ^ (n + 1) * c) ^ 4
      + 120 * (10 ^ (n + 1) * c) ^ 5 + 45 * (10 ^ (n + 1) * c) ^ 6
      + 10 * (10 ^ (n + 1) * c) ^ 7 + (10 ^ (n + 1) * c) ^ 8)), ?_⟩
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a306686.main := by
  intro n k hn hk
  obtain ⟨hk1, hk2⟩ := hk
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = 9 ^ k % 10 ^ (n + 1) := ⟨_, rfl⟩
  rw [← hk']
  have hd : 10 ^ n ∣ 10 ^ (n + 1) := ⟨10, by ring⟩
  have h1 : k' % 10 ^ n = k := by
    rw [hk', Nat.mod_mod_of_dvd _ hd, hk2]
  have h2 : k + 10 ^ n * (k' / 10 ^ n) = k' := by
    have h := Nat.mod_add_div k' (10 ^ n)
    rw [h1] at h
    exact h
  have hL : 9 ^ (10 ^ n) ≡ 1 [MOD 10 ^ (n + 1)] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd]
    have h := OMA.lift306686 n hn
    push_cast
    exact h
  have h3 : 9 ^ k' ≡ 9 ^ k [MOD 10 ^ (n + 1)] := by
    have h := (hL.pow (k' / 10 ^ n)).mul_left (9 ^ k)
    rw [← pow_mul, ← pow_add, h2, one_pow, mul_one] at h
    exact h
  rw [hk']
  rw [hk'] at h3
  exact h3
