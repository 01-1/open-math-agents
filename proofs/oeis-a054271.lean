import OMAStatements.S_oeis_a054271

/-!
Hervé's conjecture in A054271, as stated, fails for `m = 36`, which is positive, even and
not of the form `6k + 4`. Indeed `p^2 - 36 = (p - 6) * (p + 6)` is composite for every `p ≥ 8`,
so `p^2 - 36` can be the largest prime below `p^2` only for `p ≤ 7`: finitely many `p`.
-/

namespace OMA.A054271

lemma not_prime_sq_sub (p : ℕ) (hp : 8 ≤ p) : ¬ (p ^ 2 - 36).Prime := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h : (8 + k) ^ 2 - 36 = (k + 2) * (k + 14) := by
    have : (8 + k) ^ 2 = (k + 2) * (k + 14) + 36 := by ring
    omega
  rw [h]
  exact Nat.not_prime_mul (by omega) (by omega)

end OMA.A054271

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a054271.main) := by
  intro h
  have h1 := h 36 (by norm_num) (by decide) (by norm_num)
  refine h1 ((Set.finite_le_nat 7).subset ?_)
  rintro p ⟨_, _, hprime, _⟩
  by_contra hlt
  exact OMA.A054271.not_prime_sq_sub p (by have h7 : ¬ p ≤ 7 := hlt; omega) hprime
