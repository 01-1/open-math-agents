import OMAStatements.S_oeis_a158470

-- Problem: A158470, prime(k-1) and prime(k) are twin primes ending in 9 and 1.
-- Credit: @ceejcake
-- Proof: with p = prime(k-1), prime(k+1) = p + 8 and p + 7 = s^2. prime(k) is the only prime
-- strictly between p and p + 8, and it is odd. p + 6 = (s-1)(s+1) is not prime, and p + 4 is a
-- multiple of 3 (if 3 does not divide s then 3 divides p, so p = 3 and 10 = s^2, impossible).
-- So prime(k) = p + 2. Squares end in 0, 1, 4, 5, 6, 9; p, p + 2, p + 8 are odd primes other
-- than 5, which leaves p ≡ 9 (mod 10) and prime(k) ≡ 1 (mod 10).

open OMA.S_oeis_a158470

namespace OMA_A158470_Proof

lemma q_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i

lemma q_strictMono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma not_dvd_of_ne {p q : ℕ} (hq : q.Prime) (hp : p.Prime) (h : p ≠ q) : p % q ≠ 0 := by
  intro h'
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (Nat.dvd_of_mod_eq_zero h')
  omega

lemma odd_of_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.1 (hp.odd_of_ne_two h2)

lemma sq_mod_ten (s : ℕ) : s ^ 2 % 10 = 0 ∨ s ^ 2 % 10 = 1 ∨ s ^ 2 % 10 = 4 ∨
    s ^ 2 % 10 = 5 ∨ s ^ 2 % 10 = 6 ∨ s ^ 2 % 10 = 9 := by
  rw [Nat.pow_mod]
  have : s % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases (s % 10) <;> simp

lemma sq_mod_three (s : ℕ) : s ^ 2 % 3 = 0 ∨ s ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have : s % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (s % 3) <;> simp

lemma sq_ne_ten (s : ℕ) : s ^ 2 ≠ 10 := by
  intro h
  rcases Nat.lt_or_ge s 4 with h' | h'
  · interval_cases s <;> omega
  · nlinarith

/-- s^2 - 1 is not prime when s^2 ≥ 9. -/
lemma not_prime_sq_sub {b s : ℕ} (hb : b.Prime) (hs : b + 1 = s ^ 2) (h9 : 9 ≤ s ^ 2) : False := by
  have h3 : 3 ≤ s := by
    by_contra h
    interval_cases s <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hbt : b = t * (t + 2) := by
    have : b + 1 = t * (t + 2) + 1 := by rw [hs]; ring
    omega
  have hd : t ∣ b := ⟨t + 2, hbt⟩
  rcases (Nat.dvd_prime hb).1 hd with h | h
  · omega
  · rw [hbt] at h
    nlinarith

end OMA_A158470_Proof

open OMA_A158470_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a158470.main := by
  intro k hk ⟨s, hs⟩ heq
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  simp only [prime, show i + 2 - 1 = i + 1 by omega,
    show i + 2 + 1 - 1 = i + 2 by omega, Nat.add_sub_cancel] at hs heq ⊢
  set a := Nat.nth Nat.Prime i
  set b := Nat.nth Nat.Prime (i + 1)
  set c := Nat.nth Nat.Prime (i + 2)
  have ha := q_prime i
  have hb := q_prime (i + 1)
  have hc := q_prime (i + 2)
  have hab : a < b := q_strictMono (by omega)
  have hbc : b < c := q_strictMono (by omega)
  have hca : c = a + 8 := by omega
  have ha2 := ha.two_le
  have hco := odd_of_ne_two hc (by omega)
  have hbo := odd_of_ne_two hb (by omega)
  -- b ≠ a + 6
  have hb6 : b ≠ a + 6 := by
    intro h
    exact not_prime_sq_sub (s := s) hb (by omega) (by omega)
  -- b ≠ a + 4
  have hb4 : b ≠ a + 4 := by
    intro h
    rcases sq_mod_three s with h3 | h3
    · exact not_dvd_of_ne Nat.prime_three hb (by omega) (by omega)
    · have ha3 : a = 3 := by
        by_contra hne
        exact not_dvd_of_ne Nat.prime_three ha hne (by omega)
      exact sq_ne_ten s (by omega)
  have hb2 : b = a + 2 := by omega
  -- last digits
  have hsq := sq_mod_ten s
  have ha5 := not_dvd_of_ne Nat.prime_five ha (by
    intro h; rcases hsq with h' | h' | h' | h' | h' | h' <;> omega)
  have hb5 := not_dvd_of_ne Nat.prime_five hb (fun h => sq_ne_ten s (by omega))
  have hc5 := not_dvd_of_ne Nat.prime_five hc (by omega)
  have ha10 : a % 10 = 9 := by rcases hsq with h' | h' | h' | h' | h' | h' <;> omega
  exact ⟨hb2, ha10, by omega⟩
