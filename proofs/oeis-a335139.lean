import OMAStatements.S_oeis_a335139

open OMA.S_oeis_a335139

namespace OMA.X_oeis_a335139

private lemma nthPrime (n q : ℕ) (hq : q.Prime)
    (hn : Nat.count Nat.Prime q = n - 1) : p n = q := by
  unfold p
  rw [← hn, Nat.nth_count hq]

private lemma next (i prev prime q : ℕ) (ha : a (i+2) = prev) (hp : p (i+4) = prime)
    (hq : q.Prime) (hle : prev ≤ q)
    (huniq : ∀ r : ℕ, r.Prime → prev ≤ r →
      (2 * (r : ℤ) - prime).natAbs ≤ (2 * (q : ℤ) - prime).natAbs → r = q) :
    a (i+3) = q := by
  have hmin (r : ℕ) (hr : r.Prime) (hprev : prev ≤ r) :
      (2 * (q : ℤ) - prime).natAbs ≤ (2 * (r : ℤ) - prime).natAbs := by
    by_contra! h
    have he := huniq r hr hprev h.le
    simp [he] at h
  rw [a, ha, hp]
  have hex : ∃ z : ℕ, z.Prime ∧ prev ≤ z ∧ ∀ r : ℕ, r.Prime → prev ≤ r →
      (2 * (z : ℤ) - prime).natAbs ≤ (2 * (r : ℤ) - prime).natAbs :=
    ⟨q, hq, hle, hmin⟩
  have hh := Classical.epsilon_spec hex
  exact huniq _ hh.1 hh.2.1 (hh.2.2 q hq hle)

end OMA.X_oeis_a335139

open OMA.X_oeis_a335139

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have hb := h.2.2 15 (by decide)
  have a1 : a 1 = 2 := rfl
  have a2 : a 2 = 3 := rfl
  have p2 : p 2 = 3 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p3 : p 3 = 5 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p4 : p 4 = 7 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p5 : p 5 = 11 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p6 : p 6 = 13 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p7 : p 7 = 17 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p8 : p 8 = 19 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p9 : p 9 = 23 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p10 : p 10 = 29 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p11 : p 11 = 31 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p12 : p 12 = 37 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p13 : p 13 = 41 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p14 : p 14 = 43 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p15 : p 15 = 47 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have p16 : p 16 = 53 := nthPrime _ _ (by decide) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have a3 : a 3 = 3 := by
    apply next 0 3 7 3 a2 p4 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 3 ≤ r := by omega
    have hhi : r ≤ 4 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a4 : a 4 = 5 := by
    apply next 1 3 11 5 a3 p5 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 5 ≤ r := by omega
    have hhi : r ≤ 6 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a5 : a 5 = 7 := by
    apply next 2 5 13 7 a4 p6 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 6 ≤ r := by omega
    have hhi : r ≤ 7 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a6 : a 6 = 7 := by
    apply next 3 7 17 7 a5 p7 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 7 ≤ r := by omega
    have hhi : r ≤ 10 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a7 : a 7 = 11 := by
    apply next 4 7 19 11 a6 p8 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 8 ≤ r := by omega
    have hhi : r ≤ 11 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a8 : a 8 = 11 := by
    apply next 5 11 23 11 a7 p9 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 11 ≤ r := by omega
    have hhi : r ≤ 12 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a9 : a 9 = 13 := by
    apply next 6 11 29 13 a8 p10 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 13 ≤ r := by omega
    have hhi : r ≤ 16 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a10 : a 10 = 17 := by
    apply next 7 13 31 17 a9 p11 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 14 ≤ r := by omega
    have hhi : r ≤ 17 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a11 : a 11 = 19 := by
    apply next 8 17 37 19 a10 p12 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 18 ≤ r := by omega
    have hhi : r ≤ 19 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a12 : a 12 = 19 := by
    apply next 9 19 41 19 a11 p13 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 19 ≤ r := by omega
    have hhi : r ≤ 22 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a13 : a 13 = 23 := by
    apply next 10 19 43 23 a12 p14 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 20 ≤ r := by omega
    have hhi : r ≤ 23 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a14 : a 14 = 23 := by
    apply next 11 23 47 23 a13 p15 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 23 ≤ r := by omega
    have hhi : r ≤ 24 := by omega
    interval_cases r <;> first | rfl | contradiction
  have a15 : a 15 = 29 := by
    apply next 12 23 53 29 a14 p16 (by decide) (by decide)
    intro r hr hprev hd
    have hlo : 24 ≤ r := by omega
    have hhi : r ≤ 29 := by omega
    interval_cases r <;> first | rfl | contradiction
  have hs : partialSum 15 = 5 := by
    simp only [partialSum, Finset.sum_range_succ]
    norm_num [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16]
  norm_num [hs] at hb
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  nlinarith [Real.sqrt_nonneg (15 : ℝ)]
