import OMAStatements.S_oeis_a093511

-- Problem: oeis-a093511, McEachen's prime-bookend description of the Rule 45 transform of the
-- prime indicator.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- The two predicates agree at every m, so the sequences of their members agree. For m <= 5 this is
-- a finite check. For m >= 6 the triple (P(m-2), P(m-1), P(m)) of prime indicators can only be
-- 000, 001, 010, 100 or 101 (two consecutive numbers above 3 are never both prime), and Rule 45
-- keeps exactly 000, 010, 101. Taking p the largest prime below m (or m - 1, m - 2 when prime) and q
-- the next prime: 010 is the bookend p + 1, 101 is the twin interior, 000 is a non-bookend interior
-- point of a non-twin gap, while 001 and 100 are the excluded points q and p + 2 of a non-twin gap.

namespace A093511Aux

open OMA.S_oeis_a093511

theorem pb_one {n : ℕ} (h : n.Prime) : primeBit n = 1 := by simp [primeBit, h]

theorem pb_zero {n : ℕ} (h : ¬ n.Prime) : primeBit n = 0 := by simp [primeBit, h]

theorem even_not_prime {n k : ℕ} (h2 : 2 < n) (he : n = 2 * k) : ¬ n.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 2 ⟨k, he⟩
  omega

theorem odd_of_prime {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : ∃ k, p = 2 * k + 1 := by
  rcases hp.eq_two_or_odd' with h' | ⟨k, hk⟩
  · omega
  · exact ⟨k, hk⟩

theorem next_prime (p : ℕ) : ∃ q, p < q ∧ q.Prime ∧ ∀ r, p < r → r < q → ¬ r.Prime := by
  classical
  have h : ∃ q, p < q ∧ q.Prime := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq2⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun r h1 h2 hr => ?_⟩
  have := Nat.find_min' h ⟨h1, hr⟩
  omega

theorem prev_prime (m : ℕ) (hm : 6 ≤ m) :
    ∃ p, 5 ≤ p ∧ p < m ∧ p.Prime ∧ ∀ r, p < r → r < m → ¬ r.Prime := by
  classical
  refine ⟨Nat.findGreatest Nat.Prime (m - 1), ?_, ?_, ?_, ?_⟩
  · exact Nat.le_findGreatest (by omega) (by norm_num)
  · have := Nat.findGreatest_le (P := Nat.Prime) (m - 1)
    omega
  · exact Nat.findGreatest_spec (P := Nat.Prime) (m := 5) (by omega) (by norm_num)
  · intro r h1 h2
    exact Nat.findGreatest_is_greatest h1 (by omega)

theorem fwd (m : ℕ) (hm : 6 ≤ m) (ht : transformed m) : constructed m := by
  right; right; right
  obtain ⟨_, hc⟩ := ht
  unfold cell at hc
  by_cases h1 : (m - 1).Prime
  · obtain ⟨k, hk⟩ := odd_of_prime h1 (by omega)
    obtain ⟨q, hpq, hq, hbet⟩ := next_prime (m - 1)
    have hqm : q ≠ m := by
      intro h
      exact even_not_prime (k := k + 1) (by omega) (by omega) (h ▸ hq)
    exact ⟨m - 1, q, by omega, ⟨h1, hq, hpq, hbet⟩, by omega, by omega,
      Or.inr ⟨by omega, fun h => hqm h.symm⟩⟩
  · by_cases h0 : m.Prime
    · by_cases h2 : (m - 2).Prime
      · refine ⟨m - 2, m, ?_, ⟨h2, h0, by omega, ?_⟩, by omega, by omega, Or.inl (by omega)⟩
        · have h4 : m - 2 ≠ 4 := fun h => by rw [h] at h2; exact absurd h2 (by decide)
          omega
        · intro r hr1 hr2
          rw [show r = m - 1 by omega]
          exact h1
      · rw [pb_zero h2, pb_zero h1, pb_one h0] at hc
        exact absurd hc (by decide)
    · by_cases h2 : (m - 2).Prime
      · rw [pb_one h2, pb_zero h1, pb_zero h0] at hc
        exact absurd hc (by decide)
      · obtain ⟨p, hp5, hpm, hp, hbet⟩ := prev_prime m hm
        have hp1 : p ≠ m - 1 := fun h => h1 (h ▸ hp)
        have hp2 : p ≠ m - 2 := fun h => h2 (h ▸ hp)
        obtain ⟨q, hpq, hq, hbet'⟩ := next_prime p
        have hqm : m < q := by
          by_contra hcon
          rcases Nat.lt_or_ge q m with h' | h'
          · exact hbet q hpq h' hq
          · exact h0 (show q = m by omega ▸ hq)
        exact ⟨p, q, hp5, ⟨hp, hq, hpq, hbet'⟩, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩

theorem bwd (m : ℕ) (hm : 6 ≤ m) (hc : constructed m) : transformed m := by
  rcases hc with h | h | h | ⟨p, q, hp5, ⟨hp, hq, hpq, hbet⟩, h1, h2, h3⟩
  · omega
  · omega
  · omega
  refine ⟨by omega, ?_⟩
  unfold cell
  obtain ⟨kp, hkp⟩ := odd_of_prime hp (by omega)
  obtain ⟨kq, hkq⟩ := odd_of_prime hq (by omega)
  have case_p1 : m = p + 1 → Nat.testBit 45 (4 * primeBit (m - 2) + 2 * primeBit (m - 1) + primeBit m) = true := by
    intro he
    have a2 : ¬ (m - 2).Prime := even_not_prime (k := kp) (by omega) (by omega)
    have a1 : (m - 1).Prime := by rw [show m - 1 = p by omega]; exact hp
    have a0 : ¬ m.Prime := even_not_prime (k := kp + 1) (by omega) (by omega)
    rw [pb_zero a2, pb_one a1, pb_zero a0]
    decide
  have case_q1 : m = q + 1 → Nat.testBit 45 (4 * primeBit (m - 2) + 2 * primeBit (m - 1) + primeBit m) = true := by
    intro he
    have a2 : ¬ (m - 2).Prime := even_not_prime (k := kq) (by omega) (by omega)
    have a1 : (m - 1).Prime := by rw [show m - 1 = q by omega]; exact hq
    have a0 : ¬ m.Prime := even_not_prime (k := kq + 1) (by omega) (by omega)
    rw [pb_zero a2, pb_one a1, pb_zero a0]
    decide
  rcases h3 with htw | ⟨hne1, hne2⟩
  · rcases (show m = p + 1 ∨ m = p + 2 ∨ m = q + 1 by omega) with he | he | he
    · exact case_p1 he
    · have a2 : (m - 2).Prime := by rw [show m - 2 = p by omega]; exact hp
      have a1 : ¬ (m - 1).Prime := even_not_prime (k := kp + 1) (by omega) (by omega)
      have a0 : m.Prime := by rw [show m = q by omega]; exact hq
      rw [pb_one a2, pb_zero a1, pb_one a0]
      decide
    · exact case_q1 he
  · rcases (show m = p + 1 ∨ m = q + 1 ∨ (p + 2 < m ∧ m < q) by omega) with he | he | ⟨he1, he2⟩
    · exact case_p1 he
    · exact case_q1 he
    · have a2 : ¬ (m - 2).Prime := hbet _ (by omega) (by omega)
      have a1 : ¬ (m - 1).Prime := hbet _ (by omega) (by omega)
      have a0 : ¬ m.Prime := hbet _ (by omega) (by omega)
      rw [pb_zero a2, pb_zero a1, pb_zero a0]
      decide

theorem equiv (m : ℕ) : transformed m ↔ constructed m := by
  by_cases hm : 6 ≤ m
  · exact ⟨fwd m hm, bwd m hm⟩
  · have hb : ¬ bookend m := by
      rintro ⟨p, q, hp5, -, h1, -⟩
      omega
    constructor
    · intro ht
      interval_cases m
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact absurd ht (by unfold transformed cell primeBit; decide)
    · rintro (h | h | h | hb')
      · subst h
        unfold transformed cell primeBit
        decide
      · subst h
        unfold transformed cell primeBit
        decide
      · subst h
        unfold transformed cell primeBit
        decide
      · exact absurd hb' hb

end A093511Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a093511.main := by
  intro n _
  have h : OMA.S_oeis_a093511.transformed = OMA.S_oeis_a093511.constructed :=
    funext fun m => propext (A093511Aux.equiv m)
  unfold OMA.S_oeis_a093511.a OMA.S_oeis_a093511.b
  rw [h]
