import OMAStatements.S_oeis_a220848

/-! On indices of nondecreasing divisor count the sequence is strictly increasing.
A prime index also cannot collide with any smaller index. The remaining
cases are descents in divisor count with composite larger index, split
by whether this index is a nonsquare or a square. -/
namespace OMA.R_oeis_a220848_R1
open Finset OMA.S_oeis_a220848

private lemma product_square (n : ℕ) :
    (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card := by
  have swap : (∏ d ∈ n.divisors, d) = ∏ d ∈ n.divisors, n / d := by
    simpa using (Nat.prod_divisorsAntidiagonal (n := n) (fun x _ => x)).symm.trans
      (Nat.prod_divisorsAntidiagonal' (n := n) (fun x _ => x))
  rw [pow_two]
  conv_lhs => rhs; rw [swap]
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ n.divisors, n := prod_congr rfl fun d hd =>
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp

/-- Apart from the last prefix, each prefix product is at most half the full product. -/
private lemma prefix_bound (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    2 * (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) ≤ (s.card + 1) * (∏ e ∈ s, e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let z := s.max' hs
  have hz : z ∈ s := s.max'_mem hs
  let f := fun d : ℕ => ∏ e ∈ s.filter (· ≤ d), e
  let B := ∏ e ∈ s, e
  have last : f z = B := by
    dsimp [f, B]
    rw [filter_eq_self.mpr (fun i hi => s.le_max' i hi)]
  have cap (d : ℕ) (hd : d ∈ s.erase z) : 2 * f d ≤ B := by
    obtain ⟨hne, hds⟩ := mem_erase.mp hd
    have hlt := lt_of_le_of_ne (s.le_max' d hds) hne
    have hz2 : 2 ≤ z := by have := hpos d hds; omega
    have sub : s.filter (· ≤ d) ⊆ s.erase z := by
      intro x hx
      obtain ⟨hxs, hxd⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by omega, hxs⟩
    have hp := prod_dvd_prod_of_subset _ _ id sub
    have hB : 0 < ∏ e ∈ s.erase z, e := prod_pos fun e he => hpos e (mem_of_mem_erase he)
    have hle : f d ≤ ∏ e ∈ s.erase z, e := Nat.le_of_dvd hB hp
    exact (Nat.mul_le_mul hz2 hle).trans_eq (mul_prod_erase s id hz)
  change 2 * (∑ d ∈ s, f d) ≤ (s.card + 1) * B
  rw [← add_sum_erase s f hz, last, Nat.mul_add, Finset.mul_sum]
  have hc := sum_le_sum cap
  have hc' : (∑ d ∈ s.erase z, 2 * f d) ≤ (s.erase z).card * B := by simpa using hc
  have hcard := card_erase_add_one hz
  rw [← hcard]
  nlinarith only [hc']

private lemma split_last (n : ℕ) (hn : 0 < n) :
    a n = (∏ d ∈ n.divisors, d) +
      ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
  have htop := Nat.mem_divisors_self n hn.ne'
  unfold a
  rw [← add_sum_erase _ _ htop]
  congr 1
  · rw [filter_eq_self.mpr (fun d hd => Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))]
  · apply sum_congr rfl
    intro d hd
    have h := mem_erase.mp hd
    have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h.2)) h.1
    congr 1
    ext e
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨he, hed⟩
      exact ⟨⟨by omega, he⟩, hed⟩
    · tauto

private lemma power_bound (n t : ℕ) (ht : 2 ≤ t) :
    (2*n+t)^2 * n^t ≤ 4*n^2*(n+1)^t := by
  induction t, ht using Nat.le_induction with
  | base => ring_nf; omega
  | succ t ht ih =>
    have step : n*(2*n+(t+1))^2 ≤ (n+1)*(2*n+t)^2 := by
      nlinarith [Nat.mul_le_mul_left n ht, Nat.zero_le (t*t)]
    calc
      _ = (n*(2*n+(t+1))^2)*n^t := by ring
      _ ≤ ((n+1)*(2*n+t)^2)*n^t := Nat.mul_le_mul_right _ step
      _ = (n+1)*((2*n+t)^2*n^t) := by ring
      _ ≤ (n+1)*(4*n^2*(n+1)^t) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private lemma lower (n : ℕ) (hn : 1 < n) : n^n.divisors.card < (a n)^2 := by
  rw [← product_square, split_last n (by omega)]
  have hone : 1 ∈ n.divisors.erase n := by simp [hn.ne, show n ≠ 0 by omega]
  have hpos : 0 < ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨1, hone, prod_pos fun e he =>
      Nat.pos_of_mem_divisors (mem_of_mem_erase (mem_filter.mp he).1)⟩
  exact Nat.pow_lt_pow_left (by omega) (by decide)

private lemma upper (n : ℕ) (hn : 0 < n) : (a n)^2 ≤ (n+1)^n.divisors.card := by
  by_cases h1 : n = 1
  · subst n; decide +kernel
  let s := n.divisors.erase n
  let B := ∏ e ∈ s, e
  let D := ∏ e ∈ n.divisors, e
  let t := n.divisors.card
  let S := ∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e
  have htop := Nat.mem_divisors_self n hn.ne'
  have hcard : s.card + 1 = t := card_erase_add_one htop
  have hs : 1 ∈ s := by simp [s, hn.ne', Ne.symm h1]
  have ht : 2 ≤ t := by have := card_pos.mpr ⟨1, hs⟩; omega
  have hD : n*B = D := mul_prod_erase _ id htop
  have ha : a n = D + S := split_last n hn
  have hcap : 2*S ≤ t*B := by
    rw [← hcard]
    exact prefix_bound s (fun _ h => Nat.pos_of_mem_divisors (mem_of_mem_erase h))
  have hb : 2*n*a n ≤ (2*n+t)*D := by
    rw [ha, ← hD]
    nlinarith only [Nat.mul_le_mul_left n hcap]
  have hp := Nat.pow_le_pow_left hb 2
  have ps : D^2 = n^t := product_square n
  rw [Nat.mul_pow, Nat.mul_pow (2*n+t), ps] at hp
  have res := hp.trans (power_bound n t ht)
  rw [show (2*n)^2 = 4*n^2 by ring] at res
  exact Nat.le_of_mul_le_mul_left res (by positivity)

private lemma increasing (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (hc : m.divisors.card ≤ n.divisors.card) : a m < a n := by
  have step := calc
    (a m)^2 ≤ (m+1)^m.divisors.card := upper m hm
    _ ≤ n^m.divisors.card := Nat.pow_le_pow_left hmn _
    _ ≤ n^n.divisors.card := Nat.pow_le_pow_right (by omega) hc
    _ < (a n)^2 := lower n (by omega)
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.pow_le_pow_left h 2)) step)

private lemma prime_value {p : ℕ} (hp : p.Prime) : a p = 1 + p := by
  simp [a, hp.divisors, hp.one_lt.not_ge, hp.ne_one.symm, hp.one_lt.le,
    Finset.filter_insert, Finset.filter_singleton]

/-- The least prime factor of m divides every noninitial prefix product. -/
private lemma avoids_larger_prime {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hn : n.Prime) : a m ≠ a n := by
  by_cases h1 : m = 1
  · subst m
    rw [prime_value hn, show a 1 = 1 by decide +kernel]
    omega
  let f := fun d : ℕ => ∏ e ∈ m.divisors.filter (· ≤ d), e
  have one : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have f1 : f 1 = 1 := by
    apply prod_eq_one
    intro x hx
    obtain ⟨hx, hle⟩ := mem_filter.mp hx
    have := Nat.pos_of_mem_divisors hx
    omega
  have hdvd : m.minFac ∣ ∑ d ∈ m.divisors.erase 1, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd1, hdm⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hdm
    apply Finset.dvd_prod_of_mem id
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m, hm.ne'⟩,
      Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdm)⟩
  intro h
  change ∑ d ∈ m.divisors, f d = a n at h
  rw [← add_sum_erase _ _ one, f1, prime_value hn] at h
  rw [Nat.add_left_cancel h] at hdvd
  have he := hn.eq_one_or_self_of_dvd _ hdvd
  have hlo := (Nat.minFac_prime h1).two_le
  have hhi := Nat.minFac_le (n := m) hm
  omega

def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ n.Prime → n.divisors.card < m.divisors.card →
  Even n.divisors.card → a m ≠ a n

def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ n.Prime → n.divisors.card < m.divisors.card →
  Odd n.divisors.card → a m ≠ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220848.main := by
  intro evenCase oddCase
  have sep (m n : ℕ) (hm : 0 < m) (hmn : m < n) : a m ≠ a n := by
    by_cases hp : n.Prime
    · exact avoids_larger_prime hm hmn hp
    rcases le_or_gt m.divisors.card n.divisors.card with hc | hc
    · exact (increasing m n hm hmn hc).ne
    · rcases Nat.even_or_odd n.divisors.card with h | h
      · exact evenCase m n hm hmn hp hc h
      · exact oddCase m n hm hmn hp hc h
  intro m n hm hn he
  rcases lt_trichotomy m n with h | h | h
  · exact (sep m n hm h he).elim
  · exact h
  · exact (sep n m hn h he.symm).elim

end OMA.R_oeis_a220848_R1
