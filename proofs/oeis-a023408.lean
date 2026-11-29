import OMAStatements.S_oeis_a023408

namespace OMA.S_oeis_a023408





lemma invariant (k : ℕ) : 2 ^ k ∣ x56 k ∧ (1 ≤ k → x56 k + x34 k = 10 ^ k) := by
  induction k with
  | zero => simp [x56]
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, hs⟩ := ih
    have hT : 10 ^ k = 2 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    have hP : 5 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h0 : 0 < 2 ^ k := by positivity
    have h1 : 2 ^ (k + 1) ∣ 10 * 10 ^ k := ⟨5 ^ (k + 1), by rw [hT]; ring⟩
    have h2 : ¬ 2 ^ (k + 1) ∣ 10 ^ k := by
      rw [hT, pow_succ, Nat.mul_dvd_mul_iff_left h0]; omega
    have hor : 2 ^ (k + 1) ∣ x56 k + 5 * 10 ^ k ∨ 2 ^ (k + 1) ∣ x56 k + 6 * 10 ^ k := by
      rw [hu, hT, pow_succ, show 2 ^ k * u + 5 * (2 ^ k * 5 ^ k) = 2 ^ k * (u + 5 * 5 ^ k) by ring,
        show 2 ^ k * u + 6 * (2 ^ k * 5 ^ k) = 2 ^ k * (u + 6 * 5 ^ k) by ring,
        Nat.mul_dvd_mul_iff_left h0, Nat.mul_dvd_mul_iff_left h0]
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [x56, x34]
    have hs := hs hk
    simp only [x56, x34]
    split_ifs with ha hb hb
    · have := Nat.dvd_sub h1 (Nat.dvd_add ha hb)
      rw [show 10 * 10 ^ k - (x56 k + 5 * 10 ^ k + (x34 k + 3 * 10 ^ k)) = 10 ^ k by omega] at this
      exact (h2 this).elim
    · exact ⟨ha, fun _ => by rw [pow_succ]; omega⟩
    · exact ⟨hor.resolve_left ha, fun _ => by rw [pow_succ]; omega⟩
    · have := Nat.dvd_sub h1 (hor.resolve_left ha)
      rw [show 10 * 10 ^ k - (x56 k + 6 * 10 ^ k) = x34 k + 3 * 10 ^ k by omega] at this
      exact (hb this).elim

/-- The digit added at step k is 5 or 6 (resp. 3 or 4), and the numbers stay below 10^k. -/
lemma x56_succ (k : ℕ) : ∃ d, (d = 5 ∨ d = 6) ∧ x56 (k + 1) = x56 k + d * 10 ^ k := by
  simp only [x56]
  split_ifs
  · exact ⟨5, Or.inl rfl, rfl⟩
  · exact ⟨6, Or.inr rfl, rfl⟩

lemma x34_succ (k : ℕ) : ∃ e, (e = 3 ∨ e = 4) ∧ x34 (k + 1) = x34 k + e * 10 ^ k := by
  simp only [x34]
  split_ifs
  · exact ⟨3, Or.inl rfl, rfl⟩
  · exact ⟨4, Or.inr rfl, rfl⟩

lemma x56_lt (k : ℕ) : x56 k < 10 ^ k := by
  induction k with
  | zero => simp [x56]
  | succ k ih =>
    obtain ⟨d, hd, h⟩ := x56_succ k
    rw [h, pow_succ]
    rcases hd with rfl | rfl <;> omega

lemma x34_lt (k : ℕ) : x34 k < 10 ^ k := by
  induction k with
  | zero => simp [x34]
  | succ k ih =>
    obtain ⟨e, he, h⟩ := x34_succ k
    rw [h, pow_succ]
    rcases he with rfl | rfl <;> omega

lemma digit (x d k : ℕ) (hx : x < 10 ^ k) (hd : d < 10) : (x + d * 10 ^ k) / 10 ^ k % 10 = d := by
  have hpos : 0 < 10 ^ k := by positivity
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hd]

/-- Lowell's conjecture: a(n) + A023402(n) = 9 for every n > 1. -/
theorem conjecture (n : ℕ) (hn : 1 < n) : a n + b n = 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, hd, hx⟩ := x56_succ k
  obtain ⟨e, he, hy⟩ := x34_succ k
  have ha : a (k + 1) = d := by
    unfold a
    rw [Nat.add_sub_cancel, hx]
    exact digit _ _ _ (x56_lt k) (by omega)
  have hb : b (k + 1) = e := by
    unfold b
    rw [Nat.add_sub_cancel, hy]
    exact digit _ _ _ (x34_lt k) (by omega)
  rw [ha, hb]
  have s1 := (invariant k).2 (by omega)
  have s2 := (invariant (k + 1)).2 (by omega)
  rw [hx, hy, pow_succ] at s2
  have hpos : 0 < 10 ^ k := by positivity
  have : (d + e) * 10 ^ k = 9 * 10 ^ k := by nlinarith
  exact Nat.eq_of_mul_eq_mul_right hpos this

end OMA.S_oeis_a023408

theorem OMA.solution : type_of% @OMA.S_oeis_a023408.main :=
  fun n hn => OMA.S_oeis_a023408.conjecture n hn
