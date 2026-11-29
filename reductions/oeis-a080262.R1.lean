import OMAStatements.S_oeis_a080262

-- Reduction oeis-a080262.R1 of A080262 (Cunningham numbers pair up around perfect powers).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A080262 to a gap statement for perfect powers.

Proved here: the Cunningham numbers are exactly the numbers `x - 1` and `x + 1` for perfect
powers `x >= 4`, the perfect powers up to `27` are `1, 4, 8, 9, 16, 25, 27` (kernel check), and
the counting argument that gives `cunningham (2n) = perfectPower (n+2) - 1` and
`cunningham (2n+1) = perfectPower (n+2) + 1` for `n >= 5`.

Remaining hypothesis `H1`: two perfect powers `27 <= x < y` differ by at least `3`.
This is Catalan's conjecture (Mihailescu's theorem, not in Mathlib) for difference `1`
together with the open Pillai case of difference `2` (the known pair `25, 27` is below the range). -/

namespace OMA.R_oeis_a080262_R1

open OMA.S_oeis_a080262

/-- Perfect powers at least `27` are at least `3` apart. -/
def H1 : Prop :=
  ∀ x y : ℕ, IsPerfectPower x → IsPerfectPower y → 27 ≤ x → x < y → x + 3 ≤ y

/-- A bounded, decidable form of `IsPerfectPower`. -/
def ppb (m : ℕ) : Prop := ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m

instance : DecidablePred ppb := fun m => by unfold ppb; infer_instance

lemma pp_iff (m : ℕ) : IsPerfectPower m ↔ ppb m := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · rw [one_pow] at h
      subst h
      exact ⟨1, by omega, 2, by omega, le_rfl, le_rfl, by norm_num⟩
    · have h1 : a ≤ a ^ b := Nat.le_self_pow (by omega) a
      have h2 : b < 2 ^ b := Nat.lt_two_pow_self
      have h3 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
      exact ⟨a, by omega, b, by omega, ha, hb, h⟩
  · rintro ⟨a, -, b, -, ha, hb, h⟩
    exact ⟨a, b, ha, hb, h⟩

lemma pp_eq : IsPerfectPower = ppb := funext fun m => propext (pp_iff m)

lemma cun_iff (m : ℕ) :
    IsCunningham m ↔ ∃ x, IsPerfectPower x ∧ 4 ≤ x ∧ (m = x + 1 ∨ m + 1 = x) := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a ^ b, ⟨a, b, by omega, hb, rfl⟩, ?_, h⟩
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
      _ ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb
  · rintro ⟨x, ⟨a, b, ha, hb, rfl⟩, h4, h⟩
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · rw [one_pow] at h4; omega
    · exact ⟨a, b, ha2, hb, h⟩

lemma ppb_infinite : (Set.ofPred ppb).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  refine ⟨(x + 2) ^ 2, (pp_iff _).mp ⟨x + 2, 2, by omega, le_rfl, rfl⟩, ?_⟩
  nlinarith

/-- The perfect powers in increasing order, from index `0`. -/
noncomputable def Q (j : ℕ) : ℕ := Nat.nth ppb j

lemma Q_strictMono : StrictMono Q := Nat.nth_strictMono ppb_infinite

lemma Q_mem (j : ℕ) : ppb (Q j) := Nat.nth_mem_of_infinite ppb_infinite j

lemma count_ppb : Nat.count ppb 1 = 0 ∧ Nat.count ppb 4 = 1 ∧ Nat.count ppb 8 = 2 ∧
    Nat.count ppb 9 = 3 ∧ Nat.count ppb 16 = 4 ∧ Nat.count ppb 25 = 5 ∧
    Nat.count ppb 27 = 6 := by
  decide +kernel

lemma ppb_small : ppb 1 ∧ ppb 4 ∧ ppb 8 ∧ ppb 9 ∧ ppb 16 ∧ ppb 25 ∧ ppb 27 := by
  decide +kernel

lemma Q_small : Q 0 = 1 ∧ Q 1 = 4 ∧ Q 2 = 8 ∧ Q 3 = 9 ∧ Q 4 = 16 ∧ Q 5 = 25 ∧ Q 6 = 27 := by
  obtain ⟨c1, c4, c8, c9, c16, c25, c27⟩ := count_ppb
  obtain ⟨p1, p4, p8, p9, p16, p25, p27⟩ := ppb_small
  have e1 := Nat.nth_count p1
  have e4 := Nat.nth_count p4
  have e8 := Nat.nth_count p8
  have e9 := Nat.nth_count p9
  have e16 := Nat.nth_count p16
  have e25 := Nat.nth_count p25
  have e27 := Nat.nth_count p27
  rw [c1] at e1
  rw [c4] at e4
  rw [c8] at e8
  rw [c9] at e9
  rw [c16] at e16
  rw [c25] at e25
  rw [c27] at e27
  exact ⟨e1, e4, e8, e9, e16, e25, e27⟩

lemma Q_ge (j : ℕ) (hj : 6 ≤ j) : 27 ≤ Q j := by
  have := Q_strictMono.monotone hj
  rw [Q_small.2.2.2.2.2.2] at this
  exact this

/-- The small Cunningham numbers. -/
def small (j : ℕ) : ℕ :=
  if j = 0 then 3 else if j = 1 then 5 else if j = 2 then 7 else if j = 3 then 8 else
  if j = 4 then 9 else if j = 5 then 10 else if j = 6 then 15 else if j = 7 then 17 else 24

/-- The candidate enumeration of the Cunningham numbers, from index `0`. -/
noncomputable def f (j : ℕ) : ℕ :=
  if j < 9 then small j else if Even j then Q (j / 2 + 1) + 1 else Q (j / 2 + 2) - 1

lemma f_even (n : ℕ) (hn : 5 ≤ n) : f (2 * n) = Q (n + 1) + 1 := by
  unfold f
  rw [if_neg (by omega), if_pos (even_two_mul n), show 2 * n / 2 = n by omega]

lemma f_odd (n : ℕ) (hn : 4 ≤ n) : f (2 * n + 1) = Q (n + 2) - 1 := by
  unfold f
  have : ¬ Even (2 * n + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n
  rw [if_neg (by omega), if_neg this, show (2 * n + 1) / 2 = n by omega]

lemma f_small (j : ℕ) (hj : j < 9) : f j = small j := by
  unfold f; rw [if_pos hj]

lemma f_strictMono (h : H1) : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases Nat.lt_or_ge j 8 with hj | hj
  · rw [f_small j (by omega), f_small (j + 1) (by omega)]
    interval_cases j <;> decide
  · rcases Nat.lt_or_ge j 9 with hj9 | hj9
    · have : j = 8 := by omega
      subst this
      rw [f_small 8 (by omega), show 8 + 1 = 2 * 4 + 1 by rfl, f_odd 4 le_rfl,
        Q_small.2.2.2.2.2.2]
      decide
    · rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
      · rw [f_even n (by omega), f_odd n (by omega)]
        have hx := Q_ge (n + 1) (by omega)
        have hlt := Q_strictMono (show n + 1 < n + 2 by omega)
        have := h (Q (n + 1)) (Q (n + 2)) ((pp_iff _).mpr (Q_mem _))
          ((pp_iff _).mpr (Q_mem _)) hx hlt
        omega
      · rw [f_odd n (by omega), show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
          f_even (n + 1) (by omega)]
        have hx := Q_ge (n + 2) (by omega)
        have e : Q (n + 1 + 1) = Q (n + 2) := rfl
        omega

lemma f_mem (j : ℕ) : IsCunningham (f j) := by
  rw [cun_iff]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · rw [f_small j hj]
    interval_cases j
    · exact ⟨4, ⟨2, 2, by omega, le_rfl, rfl⟩, le_rfl, Or.inr rfl⟩
    · exact ⟨4, ⟨2, 2, by omega, le_rfl, rfl⟩, le_rfl, Or.inl rfl⟩
    · exact ⟨8, ⟨2, 3, by omega, by omega, rfl⟩, by omega, Or.inr rfl⟩
    · exact ⟨9, ⟨3, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
    · exact ⟨8, ⟨2, 3, by omega, by omega, rfl⟩, by omega, Or.inl rfl⟩
    · exact ⟨9, ⟨3, 2, by omega, le_rfl, rfl⟩, by omega, Or.inl rfl⟩
    · exact ⟨16, ⟨4, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
    · exact ⟨16, ⟨4, 2, by omega, le_rfl, rfl⟩, by omega, Or.inl rfl⟩
    · exact ⟨25, ⟨5, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
  · rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · rw [f_even n (by omega)]
      exact ⟨Q (n + 1), (pp_iff _).mpr (Q_mem _), by have := Q_ge (n + 1) (by omega); omega,
        Or.inl rfl⟩
    · rw [f_odd n (by omega)]
      have := Q_ge (n + 2) (by omega)
      exact ⟨Q (n + 2), (pp_iff _).mpr (Q_mem _), by omega, Or.inr (by omega)⟩

lemma f_surj (m : ℕ) (hm : IsCunningham m) : ∃ j, f j = m := by
  rw [cun_iff] at hm
  obtain ⟨x, hx, hx4, hmx⟩ := hm
  rw [pp_iff] at hx
  obtain ⟨i, -, hi⟩ := Nat.exists_lt_card_nth_eq hx
  change Q i = x at hi
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := Q_small
  rcases Nat.lt_or_ge i 6 with hi6 | hi6
  · interval_cases i
    · rw [q0] at hi; omega
    · rw [q1] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨1, rfl⟩
      · exact ⟨0, by rw [f_small 0 (by omega)]; show 3 = _; omega⟩
    · rw [q2] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨4, rfl⟩
      · exact ⟨2, by rw [f_small 2 (by omega)]; show 7 = _; omega⟩
    · rw [q3] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨5, rfl⟩
      · exact ⟨3, by rw [f_small 3 (by omega)]; show 8 = _; omega⟩
    · rw [q4] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨7, rfl⟩
      · exact ⟨6, by rw [f_small 6 (by omega)]; show 15 = _; omega⟩
    · rw [q5] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨9, by rw [show 9 = 2 * 4 + 1 by rfl, f_odd 4 le_rfl, q6]⟩
      · exact ⟨8, by rw [f_small 8 (by omega)]; show 24 = _; omega⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rcases hmx with rfl | h
    · exact ⟨2 * n, by rw [f_even n (by omega), hi]⟩
    · refine ⟨2 * (n - 1) + 1, ?_⟩
      rw [f_odd (n - 1) (by omega), show n - 1 + 2 = n + 1 by omega, hi]
      omega

lemma cun_infinite : (Set.ofPred IsCunningham).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  refine ⟨f (2 * (x + 5)), f_mem _, ?_⟩
  rw [f_even (x + 5) (by omega)]
  have h2 : x + 5 + 1 ≤ Q (x + 5 + 1) := Q_strictMono.id_le _
  omega

theorem main : H1 → type_of% @OMA.S_oeis_a080262.main := by
  intro h n hn
  have hinf := cun_infinite
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred IsCunningham),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := IsCunningham) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem k) ((f_strictMono h).strictMonoOn _)
  have hP : perfectPower (n + 2) = Q (n + 1) := by
    rw [perfectPower, Q, pp_eq, show n + 2 - 1 = n + 1 by omega]
  refine ⟨?_, ?_⟩
  · rw [cunningham, ← heq (hS _), show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
      f_odd (n - 1) (by omega), show n - 1 + 2 = n + 1 by omega, hP]
  · rw [cunningham, ← heq (hS _), show 2 * n + 1 - 1 = 2 * n by omega, f_even n hn, hP]

end OMA.R_oeis_a080262_R1
