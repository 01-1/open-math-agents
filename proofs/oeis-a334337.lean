import OMAStatements.S_oeis_a334337
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

-- Write F = n!. Every prime dividing φ(F) divides F, so multiplying F by φ(F)^j keeps its
-- prime factors and multiplies the totient by φ(F)^j.

open Finset OMA.S_oeis_a334337

lemma P (n q : ℕ) (hq : q.Prime) (h : q ∣ n.factorial.totient) : q ∣ n.factorial := by
  rcases hq.dvd_mul.1 (Nat.totient_mul_prod_primeFactors n.factorial ▸ dvd_mul_of_dvd_left h _ :
    q ∣ n.factorial * ∏ p ∈ n.factorial.primeFactors, (p - 1)) with h | h
  · exact h
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t - 1)).1 h
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.two_le
  exact hq.dvd_factorial.2 ((Nat.le_of_dvd (by omega) hqp).trans
    ((Nat.sub_le p 1).trans (pp.dvd_factorial.1 (Nat.dvd_of_mem_primeFactors hp))))

lemma T (n j : ℕ) : (n.factorial * n.factorial.totient ^ j).totient = n.factorial.totient ^ (j + 1) := by
  have hF := Nat.factorial_ne_zero n
  have ht := (Nat.totient_pos.2 (Nat.factorial_pos n)).ne'
  have hB := mul_ne_zero hF (pow_ne_zero j ht)
  have left := Nat.totient_mul_prod_primeFactors (n.factorial * n.factorial.totient ^ j)
  have right := Nat.totient_mul_prod_primeFactors n.factorial
  rw [show (n.factorial * n.factorial.totient ^ j).primeFactors = n.factorial.primeFactors by
    ext q
    simp only [Nat.mem_primeFactors, hB, hF, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, dv⟩
      rcases hq.dvd_mul.1 dv with h1 | h2
      · exact ⟨hq, h1⟩
      · exact ⟨hq, P n q hq (hq.dvd_of_dvd_pow h2)⟩
    · rintro ⟨hq, dv⟩
      exact ⟨hq, dvd_mul_of_dvd_left dv _⟩] at left
  apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp :
    0 < ∏ p ∈ n.factorial.primeFactors, p)
  rw [left, pow_succ, mul_assoc (n.factorial.totient ^ j), right]
  ring

lemma M (n j : ℕ) (hn : 0 < n) : ∃ m : ℕ, 0 < m ∧ (m * n).totient = n.factorial.totient ^ (j + 1) := by
  obtain ⟨v, hv⟩ := Nat.dvd_factorial hn le_rfl
  have : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.factorial_ne_zero n (by simpa using hv))
  have := Nat.totient_pos.2 (Nat.factorial_pos n)
  refine ⟨v * n.factorial.totient ^ j, by positivity, ?_⟩
  rw [← T, hv]
  ring_nf

theorem OMA.solution : type_of% @OMA.S_oeis_a334337.main := by
  constructor
  · intro n hn
    obtain ⟨m, hm, he⟩ := M n 2 hn
    exact ⟨m, hm, n.factorial.totient, he⟩
  · intro _ n hn
    obtain ⟨m, hm, he⟩ := M n 1 hn
    exact ⟨m, hm, n.factorial.totient, by simpa [pow_two] using he⟩
