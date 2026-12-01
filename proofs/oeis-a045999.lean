import OMAStatements.S_oeis_a045999

namespace OMA.P_oeis_a045999

open OMA.S_oeis_a045999 Polynomial

noncomputable def modX (n : ℕ) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range n, C (p.coeff i) * X ^ i

lemma coeff_modX (n : ℕ) (p : Polynomial (ZMod 2)) (k : ℕ) :
    (modX n p).coeff k = if k < n then p.coeff k else 0 := by
  simp only [modX, finsetSum_coeff, coeff_C_mul_X_pow]
  simp_rw [@eq_comm _ k]
  rw [Finset.sum_ite_eq']
  simp

lemma modX_eq_iff {n : ℕ} {p q : Polynomial (ZMod 2)} :
    modX n p = modX n q ↔ ∀ k < n, p.coeff k = q.coeff k := by
  constructor
  · intro h k hk
    have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k) h
    simpa [coeff_modX, hk] using this
  · intro h
    ext k
    rw [coeff_modX, coeff_modX]
    split_ifs with hk
    · exact h k hk
    · rfl

lemma modX_mul_right (n : ℕ) (p q : Polynomial (ZMod 2)) :
    modX n (p * modX n q) = modX n (p * q) := by
  rw [modX_eq_iff]
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij.1 + ij.2 = k := by simpa using hij
  have hj : ij.2 < n := by omega
  simp [coeff_modX, hj]

lemma modX_mul_left (n : ℕ) (p q : Polynomial (ZMod 2)) :
    modX n (modX n p * q) = modX n (p * q) := by
  rw [mul_comm, modX_mul_right, mul_comm]

lemma modX_modX_of_le {n m : ℕ} (hnm : n ≤ m) (p : Polynomial (ZMod 2)) :
    modX n (modX m p) = modX n p := by
  rw [modX_eq_iff]
  intro k hk
  simp [coeff_modX, lt_of_lt_of_le hk hnm]

lemma modX_of_natDegree_lt {n : ℕ} {p : Polynomial (ZMod 2)} (hp : p = 0 ∨ p.natDegree < n) :
    modX n p = p := by
  ext k
  rw [coeff_modX]
  split_ifs with hk
  · rfl
  · rcases hp with rfl | hdeg
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))).symm

lemma modX_one {n : ℕ} (hn : 0 < n) : modX n (1 : Polynomial (ZMod 2)) = 1 :=
  modX_of_natDegree_lt (Or.inr (by simp [hn]))

lemma natDegree_modX_lt {n : ℕ} (hn : 0 < n) (p : Polynomial (ZMod 2)) :
    (modX n p).natDegree < n := by
  by_cases h0 : modX n p = 0
  · simp [h0, hn]
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_modX, if_neg (not_lt.mpr hm)]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma char2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext k
  rw [coeff_add, coeff_zero]
  rcases zmod2_cases (p.coeff k) with h | h
  · simp [h]
  · simp [h]; decide

lemma one_add_X_pow_two : (1 + X : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ 2 := by
  ring_nf
  rw [show X * (2 : Polynomial (ZMod 2)) = X + X from by ring, char2_add_self]
  simp

lemma one_add_X_pow_pow_two (a : ℕ) :
    (1 + X : Polynomial (ZMod 2)) ^ (2 ^ a) = 1 + X ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih]
    have hsq : (1 + X ^ (2 ^ a) : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ (2 ^ a * 2) := by
      have : (1 + X ^ (2 ^ a) : Polynomial (ZMod 2)) ^ 2 =
          1 + (X ^ (2 ^ a) + X ^ (2 ^ a)) + (X ^ (2 ^ a)) ^ 2 := by ring
      rw [this, char2_add_self, add_zero, ← pow_mul]
    simpa [pow_succ] using hsq

lemma trinomial_pow_pow_two (a : ℕ) :
    (1 + X + X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ a) = 1 + X ^ (2 ^ a) + X ^ (2 ^ (a + 1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (2 : ℕ) ^ (a + 1) = 2 ^ a * 2 from Nat.pow_succ 2 a, pow_mul, ih]
    have hsq : ∀ f g h : Polynomial (ZMod 2), (f + g + h) ^ 2 = f ^ 2 + g ^ 2 + h ^ 2 := by
      intro f g h
      have : (f + g + h) ^ 2 =
          f ^ 2 + g ^ 2 + h ^ 2 + (f * g + f * g) + (f * h + f * h) + (g * h + g * h) := by ring
      rw [this, char2_add_self, char2_add_self, char2_add_self]
      simp
    rw [hsq, one_pow, ← pow_mul, ← pow_mul,
      show (2 : ℕ) ^ a * 2 = 2 ^ (a + 1) from (Nat.pow_succ 2 a).symm,
      show (2 : ℕ) ^ (a + 1) * 2 = 2 ^ (a + 1 + 1) from (Nat.pow_succ 2 (a + 1)).symm]

lemma one_add_X_sq_pow_pow_two (a : ℕ) :
    (1 + X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ a) = 1 + X ^ (2 ^ (a + 1)) := by
  rw [← one_add_X_pow_two, ← pow_mul, mul_comm, ← Nat.pow_succ, one_add_X_pow_pow_two]

lemma comp_X_sq_eq_sum (p : Polynomial (ZMod 2)) :
    p.comp (X ^ 2) = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ (2 * i) := by
  rw [comp_eq_sum_left, sum_def]
  have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (le_natDegree_of_mem_supp _ hi) (Nat.lt_succ_self _)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul]
  · intro i _ hi
    rw [mem_support_iff, not_not] at hi
    simp [hi]

lemma coeff_comp_X_sq (p : Polynomial (ZMod 2)) (j : ℕ) :
    (p.comp (X ^ 2)).coeff j = if j % 2 = 0 then p.coeff (j / 2) else 0 := by
  rw [comp_X_sq_eq_sum, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [if_pos hj]
    obtain ⟨i, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
    rw [show 2 * i / 2 = i from by omega]
    have hcongr : ∀ x ∈ Finset.range (p.natDegree + 1),
        (if 2 * i = 2 * x then p.coeff x else 0) = if x = i then p.coeff x else 0 := by
      intro x _
      simp [show (2 * i = 2 * x) ↔ (x = i) from by omega]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · rw [Finset.mem_range, not_lt] at hi
      exact (coeff_eq_zero_of_natDegree_lt hi).symm
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (by omega)]

/-! ### Decoding between `(m, Q)` and binary words -/

def revDecodeAux : ℕ → ℕ → Polynomial (ZMod 2) → List Bool
  | _, 0, _ => []
  | k, n + 1, Q => decide (k % 2 = 0) :: decide (Q.coeff (k + 1) = 0) :: revDecodeAux (k + 1) n Q

def decode (m : ℕ) (Q : Polynomial (ZMod 2)) : List Bool :=
  (revDecodeAux 0 m Q).reverse

lemma revDecodeAux_length (k n : ℕ) (Q : Polynomial (ZMod 2)) :
    (revDecodeAux k n Q).length = 2 * n := by
  induction n generalizing k with
  | zero => simp [revDecodeAux]
  | succ n ih => simp [revDecodeAux, ih, mul_add]

lemma decode_length (m : ℕ) (Q : Polynomial (ZMod 2)) :
    (decode m Q).length = 2 * m := by
  simp [decode, revDecodeAux_length]

lemma scanRuns_revDecodeAux :
    ∀ (n k : ℕ) (Q : Polynomial (ZMod 2)),
      ((k + n + 1) % 2 = 0 → Q.coeff (k + n + 1) = 0) →
      scanRuns (decide (k % 2 = 0)) (decide ((Q.coeff k = 1) ↔ k % 2 = 0))
          (decide (Q.coeff (k + 1) = 0) :: revDecodeAux (k + 1) n Q) =
        revDecodeAux k
          ((if (k + n + 1) % 2 = 1 ∧ Q.coeff (k + n + 1) = 0 then k + n + 1 else k + n + 2) - k)
          (modX (k + n + 2) ((1 + X) * Q)) := by
  intro n
  induction n with
  | zero =>
    intro k Q heven
    simp only [Nat.add_zero] at heven ⊢
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hb : decide (k % 2 = 0) = true := decide_eq_true hk
      have hodd : decide ((Q.coeff k = 1) ↔ k % 2 = 0) = decide (Q.coeff k = 1) := by simp [hk]
      rcases zmod2_cases (Q.coeff (k + 1)) with hq | hq
      · simp only [hk1, hq, decide_true, and_self, ↓reduceIte, Nat.add_sub_cancel_left, revDecodeAux]
        rw [hb, hodd]
        simp only [hq, decide_true, scanRuns, ↓reduceIte]
        have hQ' : decide ((modX (k + 2) ((1 + X) * Q)).coeff (k + 1) = 0) =
            !decide (Q.coeff k = 1) := by
          rw [coeff_modX, if_pos (by omega), add_mul, one_mul, coeff_add, coeff_X_mul, hq, zero_add]
          rcases zmod2_cases (Q.coeff k) with h | h <;> simp [h]
        rw [hQ']
      · have hne : ¬ ((k + 1) % 2 = 1 ∧ Q.coeff (k + 1) = 0) := by simp [hq]
        simp only [hne, ↓reduceIte, show k + 2 - k = 2 from by omega, revDecodeAux]
        rw [hb]
        have hq0 : decide (Q.coeff (k + 1) = 0) = false := by simp [hq]
        rw [hq0]
        simp only [scanRuns, Bool.false_eq_true, ↓reduceIte]
        have hb1 : decide ((k + 1) % 2 = 0) = false := decide_eq_false (by omega)
        have hQ'1 : decide ((modX (k + 2) ((1 + X) * Q)).coeff (k + 1) = 0) =
            decide (Q.coeff k = 1) := by
          rw [coeff_modX, if_pos (by omega), add_mul, one_mul, coeff_add, coeff_X_mul, hq]
          rcases zmod2_cases (Q.coeff k) with h | h
          · simp [h]
          · simp [h]; decide
        have hQ'2 : decide ((modX (k + 2) ((1 + X) * Q)).coeff (k + 2) = 0) = true := by
          rw [coeff_modX, if_neg (by omega)]
          rfl
        rw [hodd, hQ'1, hb1, hQ'2]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hq : Q.coeff (k + 1) = 0 := heven hk1
      have hne : ¬ ((k + 1) % 2 = 1 ∧ Q.coeff (k + 1) = 0) := by omega
      simp only [hne, ↓reduceIte, show k + 2 - k = 2 from by omega, revDecodeAux]
      have hb : decide (k % 2 = 0) = false := decide_eq_false (by omega)
      have hb1 : decide ((k + 1) % 2 = 0) = true := decide_eq_true hk1
      have hodd : decide ((Q.coeff k = 1) ↔ k % 2 = 0) = decide (Q.coeff k = 0) := by
        rcases zmod2_cases (Q.coeff k) with h | h <;> simp [h, hk]
      rw [hb]
      have hq0 : decide (Q.coeff (k + 1) = 0) = true := by simp [hq]
      rw [hq0]
      simp only [scanRuns, Bool.true_eq_false, ↓reduceIte]
      have hQ'1 : decide ((modX (k + 2) ((1 + X) * Q)).coeff (k + 1) = 0) =
          decide (Q.coeff k = 0) := by
        rw [coeff_modX, if_pos (by omega), add_mul, one_mul, coeff_add, coeff_X_mul, hq, zero_add]
      have hQ'2 : decide ((modX (k + 2) ((1 + X) * Q)).coeff (k + 2) = 0) = true := by
        rw [coeff_modX, if_neg (by omega)]
        rfl
      rw [hodd, hQ'1, hb1, hQ'2]
  | succ n ih =>
    intro k Q heven
    have heven' : (k + 1 + n + 1) % 2 = 0 → Q.coeff (k + 1 + n + 1) = 0 := by
      intro h
      rw [show k + 1 + n + 1 = k + (n + 1) + 1 from by omega] at h ⊢
      exact heven h
    have ih' := ih (k + 1) Q heven'
    have h1 : k + (n + 1) + 1 = k + 1 + n + 1 := by omega
    have h2 : k + (n + 1) + 2 = k + 1 + n + 2 := by omega
    have hm'_sub : (if (k + (n + 1) + 1) % 2 = 1 ∧ Q.coeff (k + (n + 1) + 1) = 0
        then k + (n + 1) + 1 else k + (n + 1) + 2) - k =
        ((if (k + 1 + n + 1) % 2 = 1 ∧ Q.coeff (k + 1 + n + 1) = 0
          then k + 1 + n + 1 else k + 1 + n + 2) - (k + 1)) + 1 := by
      rw [h1, h2]
      split_ifs <;> omega
    have hQ'k1 : (modX (k + (n + 1) + 2) ((1 + X) * Q)).coeff (k + 1) =
        Q.coeff (k + 1) + Q.coeff k := by
      rw [coeff_modX, if_pos (by omega), add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [hm'_sub]
    conv_rhs => rw [revDecodeAux]
    rw [← h2] at ih'
    have hb_succ : decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
    rw [revDecodeAux]
    by_cases hpb : decide (Q.coeff (k + 1) = 0) = decide (k % 2 = 0)
    · rw [scanRuns, if_pos hpb]
      have hz10 : (1 : ZMod 2) ≠ 0 := by decide
      have hz01 : (0 : ZMod 2) ≠ 1 := by decide
      have hz11 : (1 + 1 : ZMod 2) = 0 := rfl
      have hodd_succ : decide ((Q.coeff (k + 1) = 1) ↔ (k + 1) % 2 = 0) = true := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · have hk1 : (k + 1) % 2 = 1 := by omega
          rcases zmod2_cases (Q.coeff (k + 1)) with hq | hq <;>
            simp [hk, hk1, hq, hz10, hz01] at hpb ⊢ <;> try contradiction
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rcases zmod2_cases (Q.coeff (k + 1)) with hq | hq <;>
            simp [hk, hk1, hq, hz10, hz01] at hpb ⊢ <;> try contradiction
      have hnot_eq : decide ((k + 1) % 2 = 0) ≠ decide (k % 2 = 0) := by
        rw [hb_succ]; simp
      rw [scanRuns, if_neg hnot_eq]
      rw [hodd_succ] at ih'
      rw [← h2, ih']
      have hbit : (!decide ((Q.coeff k = 1) ↔ k % 2 = 0)) =
          decide ((modX (k + (n + 1) + 2) ((1 + X) * Q)).coeff (k + 1) = 0) := by
        rw [hQ'k1]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
          rcases zmod2_cases (Q.coeff (k + 1)) with hq1 | hq1 <;>
          rcases zmod2_cases (Q.coeff k) with hq0 | hq0 <;>
          simp [hk, hq1, hq0, hz10, hz01, hz11] at hpb ⊢ <;>
          try contradiction
      rw [hbit]
    · rw [scanRuns, if_neg hpb]
      have hz10 : (1 : ZMod 2) ≠ 0 := by decide
      have hz01 : (0 : ZMod 2) ≠ 1 := by decide
      have hz11 : (1 + 1 : ZMod 2) = 0 := rfl
      have hnext_eq : decide ((k + 1) % 2 = 0) = decide (Q.coeff (k + 1) = 0) := by
        rw [hb_succ]
        cases h1c : decide (Q.coeff (k + 1) = 0) <;> cases h2c : decide (k % 2 = 0) <;> simp_all
      have hodd_succ : decide ((Q.coeff (k + 1) = 1) ↔ (k + 1) % 2 = 0) = false := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · have hk1 : (k + 1) % 2 = 1 := by omega
          rcases zmod2_cases (Q.coeff (k + 1)) with hq | hq <;>
            simp [hk, hk1, hq, hz10, hz01] at hpb ⊢ <;> try contradiction
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rcases zmod2_cases (Q.coeff (k + 1)) with hq | hq <;>
            simp [hk, hk1, hq, hz10, hz01] at hpb ⊢ <;> try contradiction
      rw [hnext_eq, scanRuns, if_pos rfl, Bool.not_true]
      rw [hodd_succ, hnext_eq] at ih'
      rw [← h2, ih']
      have hbit : decide ((Q.coeff k = 1) ↔ k % 2 = 0) =
          decide ((modX (k + (n + 1) + 2) ((1 + X) * Q)).coeff (k + 1) = 0) := by
        rw [hQ'k1]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
          rcases zmod2_cases (Q.coeff (k + 1)) with hq1 | hq1 <;>
          rcases zmod2_cases (Q.coeff k) with hq0 | hq0 <;>
          simp [hk, hq1, hq0, hz10, hz01, hz11] at hpb ⊢ <;>
          try contradiction
      rw [hbit]

lemma describe_decode {m : ℕ} {Q : Polynomial (ZMod 2)} (hm : 0 < m)
    (hq0 : Q.coeff 0 = 1) (heven : m % 2 = 0 → Q.coeff m = 0) :
    let Q' := modX (m + 1) ((1 + X) * Q)
    let m' := if m % 2 = 1 ∧ Q.coeff m = 0 then m else m + 1
    describe (decode m Q) = decode m' Q' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  dsimp only [decode, describe]
  rw [List.reverse_reverse, revDecodeAux]
  have h0 : decide ((0 : ℕ) % 2 = 0) = true := rfl
  have hodd0 : decide ((Q.coeff 0 = 1) ↔ (0 : ℕ) % 2 = 0) = true := by simp [hq0]
  have hscan := scanRuns_revDecodeAux n 0 Q (by simpa [Nat.succ_eq_add_one] using heven)
  dsimp only at hscan ⊢
  simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.sub_zero, hq0, decide_true,
    Nat.zero_mod, iff_true] at hscan ⊢
  exact congrArg List.reverse hscan

/-! ### Polynomial recurrence `P_k` and its degree -/

noncomputable def polyP : ℕ → Polynomial (ZMod 2)
  | 0 => 1
  | 1 => 1
  | k + 1 =>
    let p := polyP k
    modX (k + 1) ((1 + X) ^ (k - p.natDegree + 1) * p)

lemma polyP_succ (k : ℕ) (hk : 1 ≤ k) :
    polyP (k + 1) = modX (k + 1) ((1 + X) ^ (k - (polyP k).natDegree + 1) * polyP k) := by
  cases k with
  | zero => omega
  | succ k' => simp [polyP]

lemma polyP_two : polyP 2 = 1 := by
  simp only [polyP, natDegree_one, Nat.sub_zero]
  rw [one_add_X_pow_two, mul_one]
  conv_rhs => rw [← modX_one (by omega : 0 < 2)]
  rw [modX_eq_iff]
  intro k hk
  interval_cases k <;> simp [coeff_one]

lemma polyP_three : polyP 3 = 1 + X + X ^ 2 := by
  simp only [polyP, polyP_two, natDegree_one, Nat.sub_zero]
  have h1x : (1 + X : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    rw [add_comm, ← C_1, natDegree_X_add_C, natDegree_X_pow]; omega
  have hdeg : (1 + X + X ^ 2 : Polynomial (ZMod 2)).natDegree < 3 := by
    rw [add_comm (1 + X) (X ^ 2), natDegree_add_eq_left_of_natDegree_lt h1x, natDegree_X_pow]
    omega
  rw [show (1 + X : Polynomial (ZMod 2)) ^ 3 = (1 + X) * (1 + X) ^ 2 from by ring,
    one_add_X_pow_two, mul_one, ← modX_of_natDegree_lt (Or.inr hdeg), modX_eq_iff]
  intro k hk
  interval_cases k <;> simp [add_mul, mul_add, coeff_one, coeff_X]

lemma polyP_coeff_zero (k : ℕ) (hk : 1 ≤ k) : (polyP k).coeff 0 = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [polyP]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      simp only [polyP]
      rw [coeff_modX, if_pos (by omega), mul_coeff_zero, ih hk1, mul_one]
      have hpow0 : ∀ n, ((1 + X : Polynomial (ZMod 2)) ^ n).coeff 0 = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ, mul_coeff_zero, ihn, coeff_add, coeff_one, coeff_X]; simp
      exact hpow0 _

lemma polyP_ne_zero (k : ℕ) (hk : 1 ≤ k) : polyP k ≠ 0 := by
  intro h
  have := polyP_coeff_zero k hk
  simp [h] at this

lemma polyP_natDegree_lt (k : ℕ) (hk : 1 ≤ k) : (polyP k).natDegree < k := by
  cases k with
  | zero => omega
  | succ k =>
    rcases k with _ | k
    · simp [polyP]
    · simp only [polyP]
      exact natDegree_modX_lt (by omega) _

noncomputable def invTrin (k : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range k, C (if i % 3 = 2 then (0 : ZMod 2) else 1) * X ^ i

lemma coeff_invTrin (k j : ℕ) :
    (invTrin k).coeff j = if j < k then (if j % 3 = 2 then 0 else 1) else 0 := by
  simp only [invTrin, finsetSum_coeff, coeff_C_mul_X_pow]
  simp_rw [@eq_comm _ j]
  rw [Finset.sum_ite_eq']
  simp

lemma modX_trin_mul_invTrin {k : ℕ} (hk : 0 < k) :
    modX k ((1 + X + X ^ 2) * invTrin k) = 1 := by
  conv_rhs => rw [← modX_one hk]
  rw [modX_eq_iff]
  intro j hj
  rw [add_mul, add_mul, one_mul, coeff_add, coeff_add,
    show X ^ 2 * invTrin k = invTrin k * X ^ 2 from mul_comm _ _, coeff_mul_X_pow']
  by_cases hj0 : j = 0
  · subst hj0
    simp [coeff_invTrin, hj, coeff_X_mul_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      rw [coeff_X_mul]
      simp [coeff_invTrin, hj, hk, coeff_one]
      decide
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      have hx : (X * invTrin k).coeff (j' + 2) = (invTrin k).coeff (j' + 1) := by
        rw [show j' + 2 = (j' + 1) + 1 from rfl, coeff_X_mul]
      rw [hx]
      have hj1' : j' + 1 < k := by omega
      have hj0' : j' < k := by omega
      simp only [coeff_invTrin, hj, hj1', hj0', ↓reduceIte,
        show ¬ (j' + 2 < 2) from by omega, show j' + 2 - 2 = j' from by omega, coeff_one]
      have hj_ne : j' + 2 ≠ 0 := by omega
      rw [if_neg hj_ne]
      have hmod : j' % 3 = 0 ∨ j' % 3 = 1 ∨ j' % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have h1 : (j' + 1) % 3 = 1 := by omega
        have h2 : (j' + 2) % 3 = 2 := by omega
        simp [h, h1, h2]; decide
      · have h1 : (j' + 1) % 3 = 2 := by omega
        have h2 : (j' + 2) % 3 = 0 := by omega
        simp [h, h1, h2]; decide
      · have h1 : (j' + 1) % 3 = 0 := by omega
        have h2 : (j' + 2) % 3 = 1 := by omega
        simp [h, h1, h2]; decide

def step3 (t : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (t.1 + t.2.2, t.2.1 + t.1, t.2.2 + t.2.1)

noncomputable def mod3Triple (p : Polynomial (ZMod 2)) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = 0 then p.coeff i else 0,
   ∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = 1 then p.coeff i else 0,
   ∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = 2 then p.coeff i else 0)

lemma sum_mod3_eq_of_le (p : Polynomial (ZMod 2)) (r : ℕ) {n : ℕ} (hn : p.natDegree + 1 ≤ n) :
    (∑ i ∈ Finset.range n, if i % 3 = r then p.coeff i else 0) =
      ∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = r then p.coeff i else 0 := by
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [coeff_eq_zero_of_natDegree_lt hi]
  simp

lemma mod3Triple_one_add_X_mul (p : Polynomial (ZMod 2)) :
    mod3Triple ((1 + X) * p) = step3 (mod3Triple p) := by
  have hdeg : ((1 + X) * p).natDegree + 1 ≤ p.natDegree + 2 := by
    have := natDegree_mul_le (p := 1 + X) (q := p)
    have h1x : (1 + X : Polynomial (ZMod 2)).natDegree = 1 := by
      rw [add_comm]; compute_degree!
    omega
  have hdeg0 : p.natDegree + 1 ≤ p.natDegree + 2 := by omega
  have hcomp : ∀ r : ℕ, r < 3 →
      (∑ i ∈ Finset.range (((1 + X) * p).natDegree + 1),
        if i % 3 = r then ((1 + X) * p).coeff i else 0) =
      (∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = r then p.coeff i else 0) +
      (∑ i ∈ Finset.range (p.natDegree + 1), if i % 3 = (r + 2) % 3 then p.coeff i else 0) := by
    intro r hr
    rw [← sum_mod3_eq_of_le _ r hdeg]
    have hmul : ∀ i, ((1 + X) * p).coeff i = p.coeff i + if i = 0 then 0 else p.coeff (i - 1) := by
      intro i
      cases i with
      | zero => rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, if_pos rfl]
      | succ n => rw [add_mul, one_mul, coeff_add, coeff_X_mul, if_neg (Nat.succ_ne_zero n), Nat.succ_sub_one]
    have hite_add : ∀ (c : Prop) [Decidable c] (a b : ZMod 2),
        (if c then a + b else 0) = (if c then a else 0) + (if c then b else 0) := by
      intro c _ a b; split_ifs <;> simp
    simp_rw [hmul, hite_add, Finset.sum_add_distrib]
    rw [sum_mod3_eq_of_le p r hdeg0]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mod, ↓reduceIte, ite_self, add_zero, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    have hiff : ((i + 1) % 3 = r) ↔ (i % 3 = (r + 2) % 3) := by omega
    simp [hiff]
  simp only [mod3Triple, step3]
  ext <;> simp only
  · simpa using hcomp 0 (by omega)
  · simpa using hcomp 1 (by omega)
  · simpa using hcomp 2 (by omega)

lemma mod3Triple_pow_one_add_X (M : ℕ) (hM : 1 ≤ M) :
    mod3Triple ((1 + X) ^ M) =
      if M % 3 = 1 then (1, 1, 0) else if M % 3 = 2 then (1, 0, 1) else (0, 1, 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases eq_or_lt_of_le hM with h1 | h1
    · injection h1 with h0
      subst h0
      have h1x : (1 + X : Polynomial (ZMod 2)).natDegree = 1 := by
        rw [add_comm]; exact natDegree_X_add_C 1
      rw [pow_one]
      simp only [mod3Triple, h1x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ext <;> simp [coeff_one, coeff_X] <;> decide
    · have ih' := ih (by omega)
      rw [pow_succ', mod3Triple_one_add_X_mul, ih']
      have hmod : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have hs : (M + 1) % 3 = 1 := by omega
        simp [h, hs, step3]
        decide
      · have hs : (M + 1) % 3 = 2 := by omega
        simp [h, hs, step3]
        decide
      · have hs : (M + 1) % 3 = 0 := by omega
        simp [h, hs, step3]
        decide

lemma one_add_X_sq_pow_eq_sum (M : ℕ) :
    (1 + X ^ 2 : Polynomial (ZMod 2)) ^ M =
      ∑ i ∈ Finset.range (M + 1), C (((1 + X : Polynomial (ZMod 2)) ^ M).coeff i) * X ^ (2 * i) := by
  have hcomp : (1 + X ^ 2 : Polynomial (ZMod 2)) ^ M =
      ((1 + X : Polynomial (ZMod 2)) ^ M).comp (X ^ 2) := by
    rw [pow_comp, add_comp, one_comp, X_comp]
  rw [hcomp, comp_eq_sum_left]
  have hdeg : ((1 + X : Polynomial (ZMod 2)) ^ M).natDegree ≤ M := by
    calc ((1 + X : Polynomial (ZMod 2)) ^ M).natDegree
        ≤ M * (1 + X : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
      _ ≤ M * 1 := by
        apply Nat.mul_le_mul_left
        rw [add_comm]; compute_degree!
      _ = M := mul_one M
  rw [sum_def]
  have hsub : ((1 + X : Polynomial (ZMod 2)) ^ M).support ⊆ Finset.range (M + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (le_natDegree_of_mem_supp _ hi) (Nat.lt_succ_of_le hdeg)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul]
  · intro i _ hi
    rw [mem_support_iff, not_not] at hi
    simp [hi]

lemma coeff_invTrin_mul_pow {N M : ℕ} (hN : 3 ∣ N) (hM1 : 1 ≤ M) (hMN : M < N) :
    (invTrin (N + M - 1) * (1 + X ^ 2) ^ M).coeff (N + M - 2) = 1 := by
  set k := N + M - 1
  have hk2 : N + M - 2 = k - 1 := by omega
  rw [hk2, one_add_X_sq_pow_eq_sum, Finset.mul_sum, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (M + 1),
      (invTrin k * (C (((1 + X : Polynomial (ZMod 2)) ^ M).coeff i) * X ^ (2 * i))).coeff (k - 1) =
      (if (M + 1 + i) % 3 = 2 then 0 else 1) * ((1 + X : Polynomial (ZMod 2)) ^ M).coeff i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← mul_assoc, mul_comm (invTrin k) (C _), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
    rcases hN with ⟨q, hq⟩
    by_cases hle : 2 * i ≤ k - 1
    · rw [if_pos hle]
      have hlt : k - 1 - 2 * i < k := by omega
      rw [coeff_invTrin, if_pos hlt]
      have hmod : (k - 1 - 2 * i) % 3 = (M + 1 + i) % 3 := by omega
      rw [hmod, mul_comm]
    · rw [if_neg hle, mul_zero]
      have heq : M = N - 1 ∧ i = M := by omega
      rcases heq with ⟨rfl, rfl⟩
      have hmod : (N - 1 + 1 + (N - 1)) % 3 = 2 := by omega
      simp [hmod]
  rw [Finset.sum_congr rfl hterm]
  have hdeg : ((1 + X : Polynomial (ZMod 2)) ^ M).natDegree + 1 ≤ M + 1 := by
    have h1 : ((1 + X : Polynomial (ZMod 2)) ^ M).natDegree ≤ M := by
      calc ((1 + X : Polynomial (ZMod 2)) ^ M).natDegree
          ≤ M * (1 + X : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
        _ ≤ M * 1 := Nat.mul_le_mul_left _ (by rw [add_comm]; compute_degree!)
        _ = M := mul_one M
    omega
  have hsplit : ∀ r : ℕ, r < 3 →
      (∑ i ∈ Finset.range (M + 1), if i % 3 = r then ((1 + X : Polynomial (ZMod 2)) ^ M).coeff i else 0) =
      ∑ i ∈ Finset.range (((1 + X : Polynomial (ZMod 2)) ^ M).natDegree + 1),
        if i % 3 = r then ((1 + X : Polynomial (ZMod 2)) ^ M).coeff i else 0 :=
    fun r _ => sum_mod3_eq_of_le _ r hdeg
  have hmt := mod3Triple_pow_one_add_X M hM1
  simp only [mod3Triple] at hmt
  have hmodM : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
  rcases hmodM with hm | hm | hm
  · have hite : ∀ i, (if (M + 1 + i) % 3 = 2 then (0 : ZMod 2) else 1) =
        (if i % 3 = 0 then 1 else 0) + (if i % 3 = 2 then 1 else 0) := by
      intro i
      have h1 : (M + 1 + i) % 3 = (1 + i % 3) % 3 := by omega
      have h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases h2 with hi | hi | hi <;> (rw [h1, hi]; decide)
    simp_rw [hite, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [hsplit 0 (by omega), hsplit 2 (by omega)]
    simp only [hm] at hmt
    have h0 := congrArg Prod.fst hmt
    have h2 := congrArg (fun t => t.2.2) hmt
    dsimp only at h0 h2
    rw [h0, h2]
    decide
  · have hite : ∀ i, (if (M + 1 + i) % 3 = 2 then (0 : ZMod 2) else 1) =
        (if i % 3 = 1 then 1 else 0) + (if i % 3 = 2 then 1 else 0) := by
      intro i
      have h1 : (M + 1 + i) % 3 = (2 + i % 3) % 3 := by omega
      have h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases h2 with hi | hi | hi <;> (rw [h1, hi]; decide)
    simp_rw [hite, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [hsplit 1 (by omega), hsplit 2 (by omega)]
    simp only [hm] at hmt
    have h1 := congrArg (fun t => t.2.1) hmt
    have h2 := congrArg (fun t => t.2.2) hmt
    dsimp only at h1 h2
    rw [h1, h2]
    decide
  · have hite : ∀ i, (if (M + 1 + i) % 3 = 2 then (0 : ZMod 2) else 1) =
        (if i % 3 = 0 then 1 else 0) + (if i % 3 = 1 then 1 else 0) := by
      intro i
      have h1 : (M + 1 + i) % 3 = i % 3 := by omega
      have h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases h2 with hi | hi | hi <;> (rw [h1, hi]; decide)
    simp_rw [hite, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [hsplit 0 (by omega), hsplit 1 (by omega)]
    simp only [hm] at hmt
    have h0 := congrArg Prod.fst hmt
    have h1 := congrArg (fun t => t.2.1) hmt
    dsimp only at h0 h1
    rw [h0, h1]
    decide

lemma polyP_three_inv :
    modX 4 ((1 + X + X ^ 2) * polyP 3) = modX 4 (1 + X ^ 2) := by
  rw [polyP_three, modX_eq_iff]
  intro k hk
  have hsq : (1 + X + X ^ 2 : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ 2 + X ^ 4 := by
    simpa using trinomial_pow_pow_two 1
  rw [← sq, hsq]
  interval_cases k <;> simp [coeff_add, coeff_one, coeff_X_pow] <;> decide

lemma trin_natDegree : (1 + X + X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := by
  have h1x : (1 + X : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    rw [add_comm, ← C_1, natDegree_X_add_C, natDegree_X_pow]; omega
  rw [add_comm (1 + X) (X ^ 2), natDegree_add_eq_left_of_natDegree_lt h1x, natDegree_X_pow]

lemma trin_monic : (1 + X + X ^ 2 : Polynomial (ZMod 2)).Monic := by
  have h1x : (1 + X : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    rw [add_comm, ← C_1, natDegree_X_add_C, natDegree_X_pow]; omega
  rw [add_comm (1 + X) (X ^ 2)]
  exact (monic_X_pow 2).add_of_left (degree_lt_degree h1x)

lemma coeff_trin_mul_X_pow (n j : ℕ) :
    ((1 + X + X ^ 2 : Polynomial (ZMod 2)) * X ^ n).coeff j =
      (if j = n then 1 else 0) + (if j = n + 1 then 1 else 0) + (if j = n + 2 then 1 else 0) := by
  rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, coeff_X_pow,
    show (X : Polynomial (ZMod 2)) * X ^ n = X ^ (n + 1) from by ring, coeff_X_pow,
    show (X ^ 2 : Polynomial (ZMod 2)) * X ^ n = X ^ (n + 2) from by ring, coeff_X_pow]

lemma polyP_block_range (N : ℕ) (hN3 : 3 ∣ N) (hN_ge3 : 3 ≤ N)
    (hbase : modX (N + 1) ((1 + X + X ^ 2) * polyP N) = modX (N + 1) (1 + X ^ 2)) :
    ∀ r ≤ N - 2,
      modX (N + r + 1) ((1 + X + X ^ 2) * polyP (N + r)) =
        modX (N + r + 1) ((1 + X ^ 2) ^ (r + 1)) ∧
      (polyP (N + r)).natDegree = N + r - 1 := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨by simpa using hbase, ?_⟩
    have hlt := polyP_natDegree_lt N (by omega)
    have hbase' : modX N ((1 + X + X ^ 2) * polyP N) = modX N (1 + X ^ 2) := by
      have := congrArg (modX N) hbase
      rwa [modX_modX_of_le (by omega), modX_modX_of_le (by omega)] at this
    have heq : modX N (polyP N) = modX N (invTrin N * (1 + X ^ 2)) := by
      calc modX N (polyP N)
          = modX N (1 * polyP N) := by rw [one_mul]
        _ = modX N (modX N ((1 + X + X ^ 2) * invTrin N) * polyP N) := by
          rw [modX_trin_mul_invTrin (by omega)]
        _ = modX N (invTrin N * modX N ((1 + X + X ^ 2) * polyP N)) := by
          rw [modX_mul_left]
          conv_rhs => rw [modX_mul_right]
          congr 1; ring
        _ = modX N (invTrin N * modX N (1 + X ^ 2)) := by rw [hbase']
        _ = modX N (invTrin N * (1 + X ^ 2)) := by rw [modX_mul_right]
    have hcoeff : (polyP N).coeff (N - 1) = 1 := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff (N - 1)) heq
      simp only [coeff_modX, if_pos (by omega : N - 1 < N)] at this
      rw [this]
      have hres := coeff_invTrin_mul_pow hN3 (le_refl 1) (by omega : 1 < N)
      rw [pow_one, show N + 1 - 1 = N from by omega, show N + 1 - 2 = N - 1 from by omega] at hres
      exact hres
    have hge : N - 1 ≤ (polyP N).natDegree :=
      le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    rw [Nat.add_zero]
    omega
  | succ r ihr =>
    obtain ⟨ih_mod, ih_deg⟩ := ihr (by omega)
    set k := N + r
    have hstep : polyP (k + 1) = modX (k + 1) ((1 + X ^ 2) * polyP k) := by
      rw [polyP_succ k (by omega), ih_deg]
      have hexp : k - (k - 1) + 1 = 2 := by omega
      rw [hexp, one_add_X_pow_two]
    have hpk_deg_lt : (polyP k).natDegree < k := ih_deg ▸ by omega
    have hpk_coeff : (polyP k).coeff (k - 1) = 1 := by
      have hne := polyP_ne_zero k (by omega)
      have hlead : (polyP k).leadingCoeff = 1 := by
        rcases zmod2_cases (polyP k).leadingCoeff with h | h
        · exfalso; exact leadingCoeff_eq_zero.mp h |> hne
        · exact h
      simpa [leadingCoeff, ih_deg] using hlead
    have hU_eq : (1 + X ^ 2) * polyP k = polyP (k + 1) + X ^ (k + 1) := by
      ext j
      rw [hstep, coeff_add, coeff_modX, coeff_X_pow]
      rcases lt_trichotomy j (k + 1) with hj | rfl | hj
      · rw [if_pos hj, if_neg hj.ne, add_zero]
      · have hmul : ((1 + X ^ 2) * polyP k).coeff (k + 1) =
            (polyP k).coeff (k + 1) + if 2 ≤ k + 1 then (polyP k).coeff (k + 1 - 2) else 0 := by
          rw [add_mul, one_mul, coeff_add, mul_comm (X ^ 2), coeff_mul_X_pow']
        rw [if_neg (lt_irrefl _), zero_add, if_pos rfl, hmul, if_pos (by omega : 2 ≤ k + 1),
          coeff_eq_zero_of_natDegree_lt (by omega : (polyP k).natDegree < k + 1),
          show k + 1 - 2 = k - 1 from by omega, hpk_coeff, zero_add]
      · have hmul : ((1 + X ^ 2) * polyP k).coeff j =
            (polyP k).coeff j + if 2 ≤ j then (polyP k).coeff (j - 2) else 0 := by
          rw [add_mul, one_mul, coeff_add, mul_comm (X ^ 2), coeff_mul_X_pow']
        rw [if_neg (not_lt.mpr hj.le), zero_add, if_neg hj.ne', hmul]
        have h1 : (polyP k).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (polyP k).coeff (j - 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, h2]
    have hmod : modX (k + 2) ((1 + X + X ^ 2) * polyP (k + 1)) =
        modX (k + 2) ((1 + X ^ 2) ^ (r + 2)) := by
      rw [modX_eq_iff]
      intro j hj
      have hU_mul : (1 + X + X ^ 2) * ((1 + X ^ 2) * polyP k) =
          (1 + X + X ^ 2) * polyP (k + 1) + (1 + X + X ^ 2) * X ^ (k + 1) := by
        rw [hU_eq, mul_add]
      have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp hj
      rcases eq_or_lt_of_le hj_le with rfl | hjlt
      · have hL := congrArg (fun f : Polynomial (ZMod 2) => f.coeff (k + 1)) hU_mul
        rw [coeff_add, coeff_trin_mul_X_pow] at hL
        simp only [if_pos rfl, if_neg (by omega : k + 1 ≠ k + 1 + 1),
          if_neg (by omega : k + 1 ≠ k + 1 + 2), add_zero] at hL
        have hU_lhs : ((1 + X + X ^ 2) * ((1 + X ^ 2) * polyP k)).coeff (k + 1) =
            ((1 + X + X ^ 2) * polyP k).coeff (k + 1) +
            ((1 + X + X ^ 2) * polyP k).coeff (k - 1) := by
          rw [mul_left_comm, add_mul, one_mul, coeff_add, mul_comm (X ^ 2), coeff_mul_X_pow',
            if_pos (by omega : 2 ≤ k + 1), show k + 1 - 2 = k - 1 from by omega]
        have hlead_tri : ((1 + X + X ^ 2) * polyP k).coeff (k + 1) = 1 := by
          have hdeg_tri : ((1 + X + X ^ 2) * polyP k).natDegree = k + 1 := by
            rw [trin_monic.natDegree_mul' (polyP_ne_zero k (by omega)), ih_deg, trin_natDegree]
            omega
          have hne_tri : (1 + X + X ^ 2) * polyP k ≠ 0 := by
            intro h0
            have := congrArg natDegree h0
            rw [hdeg_tri, natDegree_zero] at this
            omega
          have hl : ((1 + X + X ^ 2) * polyP k).leadingCoeff = 1 := by
            rcases zmod2_cases ((1 + X + X ^ 2) * polyP k).leadingCoeff with h | h
            · exfalso; exact leadingCoeff_eq_zero.mp h |> hne_tri
            · exact h
          simpa [leadingCoeff, hdeg_tri] using hl
        have hkm1 : ((1 + X + X ^ 2) * polyP k).coeff (k - 1) =
            ((1 + X ^ 2) ^ (r + 1)).coeff (k - 1) := by
          have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff (k - 1)) ih_mod
          simpa [coeff_modX, show k - 1 < k + 1 from by omega] using this
        have hrhs_deg : ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (r + 1)).natDegree ≤ 2 * (r + 1) := by
          calc ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (r + 1)).natDegree
              ≤ (r + 1) * (1 + X ^ 2 : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
            _ ≤ (r + 1) * 2 := Nat.mul_le_mul_left _ (by compute_degree!)
            _ = 2 * (r + 1) := by ring
        have hrhs_zero : ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (r + 1)).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        have hrhs_next : ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (r + 2)).coeff (k + 1) =
            ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (r + 1)).coeff (k - 1) := by
          rw [pow_succ', add_mul, one_mul, coeff_add, mul_comm (X ^ 2), coeff_mul_X_pow',
            if_pos (by omega : 2 ≤ k + 1), show k + 1 - 2 = k - 1 from by omega, hrhs_zero,
            zero_add]
        rw [hU_lhs, hlead_tri, hkm1] at hL
        have hfin : ((1 + X + X ^ 2) * polyP (k + 1)).coeff (k + 1) =
            ((1 + X ^ 2) ^ (r + 1)).coeff (k - 1) := by
          rw [add_comm 1 _] at hL
          exact (add_right_cancel hL).symm
        rw [hfin, hrhs_next]
      · have hL := congrArg (fun f : Polynomial (ZMod 2) => f.coeff j) hU_mul
        rw [coeff_add, coeff_trin_mul_X_pow] at hL
        simp only [if_neg (by omega : j ≠ k + 1), if_neg (by omega : j ≠ k + 1 + 1),
          if_neg (by omega : j ≠ k + 1 + 2), add_zero] at hL
        rw [← hL, mul_left_comm]
        have hm1 : modX (k + 1) ((1 + X ^ 2) * ((1 + X + X ^ 2) * polyP k)) =
            modX (k + 1) ((1 + X ^ 2) * ((1 + X ^ 2) ^ (r + 1))) := by
          rw [← modX_mul_right, ih_mod, modX_mul_right]
        have hm2 := congrArg (fun f : Polynomial (ZMod 2) => f.coeff j) hm1
        simpa [coeff_modX, hjlt, ← pow_succ'] using hm2
    refine ⟨hmod, ?_⟩
    have hlt := polyP_natDegree_lt (k + 1) (by omega)
    have hmod' : modX (k + 1) ((1 + X + X ^ 2) * polyP (k + 1)) =
        modX (k + 1) ((1 + X ^ 2) ^ (r + 2)) := by
      have := congrArg (modX (k + 1)) hmod
      rwa [modX_modX_of_le (by omega), modX_modX_of_le (by omega)] at this
    have heq : modX (k + 1) (polyP (k + 1)) =
        modX (k + 1) (invTrin (k + 1) * (1 + X ^ 2) ^ (r + 2)) := by
      calc modX (k + 1) (polyP (k + 1))
          = modX (k + 1) (1 * polyP (k + 1)) := by rw [one_mul]
        _ = modX (k + 1) (modX (k + 1) ((1 + X + X ^ 2) * invTrin (k + 1)) * polyP (k + 1)) := by
          rw [modX_trin_mul_invTrin (by omega)]
        _ = modX (k + 1) (invTrin (k + 1) * modX (k + 1) ((1 + X + X ^ 2) * polyP (k + 1))) := by
          rw [modX_mul_left]
          conv_rhs => rw [modX_mul_right]
          congr 1; ring
        _ = modX (k + 1) (invTrin (k + 1) * modX (k + 1) ((1 + X ^ 2) ^ (r + 2))) := by
          rw [hmod']
        _ = modX (k + 1) (invTrin (k + 1) * (1 + X ^ 2) ^ (r + 2)) := by rw [modX_mul_right]
    have hcoeff : (polyP (k + 1)).coeff k = 1 := by
      have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k) heq
      simp only [coeff_modX, if_pos (by omega : k < k + 1)] at this
      rw [this]
      have hres := coeff_invTrin_mul_pow hN3 (by omega : 1 ≤ r + 2) (by omega : r + 2 < N)
      rw [show N + (r + 2) - 1 = k + 1 from by omega,
        show N + (r + 2) - 2 = k from by omega] at hres
      exact hres
    have hge : k ≤ (polyP (k + 1)).natDegree :=
      le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    rw [show N + (r + 1) = k + 1 from by omega]
    omega

lemma polyP_block_end (a : ℕ)
    (hprev_mod : modX (2 * (3 * 2 ^ a) - 1) ((1 + X + X ^ 2) * polyP (2 * (3 * 2 ^ a) - 2)) =
        modX (2 * (3 * 2 ^ a) - 1) ((1 + X ^ 2) ^ (3 * 2 ^ a - 2 + 1)))
    (hprev_deg : (polyP (2 * (3 * 2 ^ a) - 2)).natDegree = 2 * (3 * 2 ^ a) - 2 - 1) :
    let N := 3 * 2 ^ a
    polyP (2 * N - 1) = (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1) ∧
    (polyP (2 * N - 1)).natDegree = 2 ^ (a + 2) - 2 ∧
    modX (2 * N + 1) ((1 + X + X ^ 2) * polyP (2 * N)) = modX (2 * N + 1) (1 + X ^ 2) := by
  set N := 3 * 2 ^ a
  have hN_ge3 : 3 ≤ N := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    omega
  have hstep_2Nm1 : polyP (2 * N - 1) =
      modX (2 * N - 1) ((1 + X ^ 2) * polyP (2 * N - 2)) := by
    have hsub : 2 * N - 1 = (2 * N - 2) + 1 := by omega
    rw [hsub, polyP_succ (2 * N - 2) (by omega)]
    have h1 : (2 * N - 2) - (polyP (2 * N - 2)).natDegree + 1 = 2 := by omega
    rw [h1, one_add_X_pow_two]
  have hmod_2Nm1 : modX (2 * N - 1) ((1 + X + X ^ 2) * polyP (2 * N - 1)) =
      modX (2 * N - 1) ((1 + X + X ^ 2) ^ (2 ^ (a + 1))) := by
    rw [hstep_2Nm1, modX_mul_right, mul_left_comm (1 + X + X ^ 2)]
    have hprev_mod' : modX (2 * N - 1) ((1 + X + X ^ 2) * polyP (2 * N - 2)) =
        modX (2 * N - 1) ((1 + X ^ 2) ^ (N - 2 + 1)) := hprev_mod
    have hm1 : modX (2 * N - 1) ((1 + X ^ 2) * ((1 + X + X ^ 2) * polyP (2 * N - 2))) =
        modX (2 * N - 1) ((1 + X ^ 2) * ((1 + X ^ 2) ^ (N - 2 + 1))) := by
      rw [← modX_mul_right, hprev_mod', modX_mul_right]
    rw [hm1, ← pow_succ', show N - 2 + 1 + 1 = N from by omega]
    have hpowN : (1 + X ^ 2 : Polynomial (ZMod 2)) ^ N =
        (1 + X + X ^ 2) ^ (2 ^ (a + 1)) + X ^ (3 * 2 ^ (a + 1)) := by
      have hN_split : N = 2 ^ a + 2 ^ (a + 1) := by
        simp only [N, Nat.pow_succ]; ring
      rw [hN_split, pow_add, one_add_X_sq_pow_pow_two a, one_add_X_sq_pow_pow_two (a + 1),
        trinomial_pow_pow_two (a + 1)]
      have hexp : X ^ (2 ^ (a + 1)) * X ^ (2 ^ (a + 1 + 1)) =
          (X ^ (3 * 2 ^ (a + 1)) : Polynomial (ZMod 2)) := by
        rw [← pow_add]; congr 1; rw [Nat.pow_succ]; ring
      calc (1 + X ^ (2 ^ (a + 1))) * (1 + X ^ (2 ^ (a + 1 + 1)))
          = 1 + X ^ (2 ^ (a + 1)) + X ^ (2 ^ (a + 1 + 1)) +
              X ^ (2 ^ (a + 1)) * X ^ (2 ^ (a + 1 + 1)) := by ring
        _ = 1 + X ^ (2 ^ (a + 1)) + X ^ (2 ^ (a + 1 + 1)) + X ^ (3 * 2 ^ (a + 1)) := by
            rw [hexp]
    rw [hpowN, modX_eq_iff]
    intro j hj
    have h3 : 2 * N - 1 < 3 * 2 ^ (a + 1) := by
      simp only [N, Nat.pow_succ]; omega
    rw [coeff_add, coeff_X_pow, if_neg (by omega), add_zero]
  have hpow2_ge1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
  have hdeg_p2Nm1 : ((1 + X + X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ (a + 1) - 1)).natDegree =
      2 ^ (a + 2) - 2 := by
    rw [trin_monic.natDegree_pow, trin_natDegree]
    rw [show 2 ^ (a + 2) = 2 * 2 ^ (a + 1) from by rw [Nat.pow_succ]; ring]
    omega
  have hp2Nm1_eq : polyP (2 * N - 1) = (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1) := by
    have h1 : modX (2 * N - 1) (polyP (2 * N - 1)) =
        modX (2 * N - 1) ((1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)) := by
      calc modX (2 * N - 1) (polyP (2 * N - 1))
          = modX (2 * N - 1) (1 * polyP (2 * N - 1)) := by rw [one_mul]
        _ = modX (2 * N - 1)
              (modX (2 * N - 1) ((1 + X + X ^ 2) * invTrin (2 * N - 1)) * polyP (2 * N - 1)) := by
            rw [modX_trin_mul_invTrin (by omega)]
        _ = modX (2 * N - 1)
              (invTrin (2 * N - 1) * modX (2 * N - 1) ((1 + X + X ^ 2) * polyP (2 * N - 1))) := by
            rw [modX_mul_left]
            conv_rhs => rw [modX_mul_right]
            congr 1; ring
        _ = modX (2 * N - 1)
              (invTrin (2 * N - 1) * modX (2 * N - 1) ((1 + X + X ^ 2) ^ (2 ^ (a + 1)))) := by
            rw [hmod_2Nm1]
        _ = modX (2 * N - 1) (invTrin (2 * N - 1) * ((1 + X + X ^ 2) *
              (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1))) := by
            rw [modX_mul_right, ← pow_succ', Nat.sub_add_cancel hpow2_ge1]
        _ = modX (2 * N - 1) (modX (2 * N - 1) ((1 + X + X ^ 2) * invTrin (2 * N - 1)) *
              (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)) := by
            rw [modX_mul_left]
            congr 1; ring
        _ = modX (2 * N - 1) ((1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)) := by
            rw [modX_trin_mul_invTrin (by omega), one_mul]
    have hlt1 := polyP_natDegree_lt (2 * N - 1) (by omega)
    have hlt2 : ((1 + X + X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ (a + 1) - 1)).natDegree < 2 * N - 1 := by
      rw [hdeg_p2Nm1]
      have hpow_le : 2 ^ (a + 1) ≥ 2 := by
        have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
        rw [Nat.pow_succ]; omega
      rw [show 2 ^ (a + 2) = 2 * 2 ^ (a + 1) from by rw [Nat.pow_succ]; ring]
      have hN2 : 2 * N = 3 * 2 ^ (a + 1) := by simp [N, Nat.pow_succ]; ring
      omega
    rw [modX_of_natDegree_lt (Or.inr hlt1), modX_of_natDegree_lt (Or.inr hlt2)] at h1
    exact h1
  have hdeg_2Nm1 : (polyP (2 * N - 1)).natDegree = 2 ^ (a + 2) - 2 := by
    rw [hp2Nm1_eq, hdeg_p2Nm1]
  have h2N_mod : modX (2 * N + 1) ((1 + X + X ^ 2) * polyP (2 * N)) =
      modX (2 * N + 1) (1 + X ^ 2) := by
    have hstep2N : polyP (2 * N) =
        modX (2 * N) ((1 + X) ^ (2 ^ (a + 1) + 2) * (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)) := by
      have hsub : 2 * N = (2 * N - 1) + 1 := by omega
      rw [hsub, polyP_succ (2 * N - 1) (by omega), hdeg_2Nm1, hp2Nm1_eq]
      have hexp : (2 * N - 1) - (2 ^ (a + 2) - 2) + 1 = 2 ^ (a + 1) + 2 := by
        have hpow2 : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by rw [Nat.pow_succ]; ring
        have hN2 : 2 * N = 3 * 2 ^ (a + 1) := by simp [N, Nat.pow_succ]; ring
        have h2a1 : 2 ≤ 2 ^ (a + 1) := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
          rw [Nat.pow_succ]; omega
        omega
      rw [hexp]
    set U : Polynomial (ZMod 2) :=
      (1 + X) ^ (2 ^ (a + 1) + 2) * (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)
    have h1x_monic : (1 + X : Polynomial (ZMod 2)).Monic := by
      rw [add_comm]; exact monic_X_add_C 1
    have h1x_deg : (1 + X : Polynomial (ZMod 2)).natDegree = 1 := by
      rw [add_comm, ← C_1, natDegree_X_add_C]
    have hU_monic : U.Monic := (h1x_monic.pow _).mul (trin_monic.pow _)
    have hU_deg : U.natDegree = 2 * N := by
      dsimp only [U]
      rw [Monic.natDegree_mul' (h1x_monic.pow _) (trin_monic.pow _).ne_zero,
        h1x_monic.natDegree_pow, trin_monic.natDegree_pow, h1x_deg, trin_natDegree]
      have hN2 : 2 * N = 3 * 2 ^ (a + 1) := by simp [N, Nat.pow_succ]; ring
      omega
    have hU_eq : U = polyP (2 * N) + X ^ (2 * N) := by
      ext j
      rw [hstep2N, coeff_add, coeff_modX, coeff_X_pow]
      rcases lt_trichotomy j (2 * N) with hj | rfl | hj
      · rw [if_pos hj, if_neg hj.ne, add_zero]
      · rw [if_neg (lt_irrefl _), zero_add, if_pos rfl]
        have hl : U.leadingCoeff = 1 := hU_monic.leadingCoeff
        simpa [leadingCoeff, hU_deg] using hl
      · rw [if_neg (not_lt.mpr hj.le), zero_add, if_neg hj.ne']
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hU_mul : (1 + X + X ^ 2) * U = 1 + X ^ 2 + X ^ (2 * N) + X ^ (2 * N + 2) := by
      have hU_prod : (1 + X + X ^ 2) * U =
          ((1 + X + X ^ 2) ^ (2 ^ (a + 1)) * (1 + X) ^ (2 ^ (a + 1))) * (1 + X) ^ 2 := by
        dsimp [U]
        rw [pow_add]
        calc (1 + X + X ^ 2) * (((1 + X) ^ (2 ^ (a + 1)) * (1 + X) ^ 2) *
              (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1))
            = ((1 + X + X ^ 2) * (1 + X + X ^ 2) ^ (2 ^ (a + 1) - 1)) *
                (1 + X) ^ (2 ^ (a + 1)) * (1 + X) ^ 2 := by ring
          _ = ((1 + X + X ^ 2) ^ (2 ^ (a + 1)) * (1 + X) ^ (2 ^ (a + 1))) * (1 + X) ^ 2 := by
              rw [← pow_succ', Nat.sub_add_cancel hpow2_ge1]
      rw [hU_prod, trinomial_pow_pow_two (a + 1), one_add_X_pow_pow_two (a + 1),
        one_add_X_pow_two]
      have hprod1 : ((1 + X ^ (2 ^ (a + 1)) + X ^ (2 ^ (a + 2)) : Polynomial (ZMod 2)) *
          (1 + X ^ (2 ^ (a + 1)))) = 1 + X ^ (2 * N) := by
        have h1 : (X ^ (2 ^ (a + 1)) : Polynomial (ZMod 2)) * X ^ (2 ^ (a + 1)) =
            X ^ (2 ^ (a + 2)) := by
          rw [← pow_add]; congr 1; rw [Nat.pow_succ]; ring
        have h2 : (X ^ (2 ^ (a + 2)) : Polynomial (ZMod 2)) * X ^ (2 ^ (a + 1)) =
            X ^ (2 * N) := by
          rw [← pow_add]; congr 1; simp [N, Nat.pow_succ]; ring
        calc (1 + X ^ (2 ^ (a + 1)) + X ^ (2 ^ (a + 2))) * (1 + X ^ (2 ^ (a + 1)))
            = 1 + (X ^ (2 ^ (a + 1)) + X ^ (2 ^ (a + 1))) +
                (X ^ (2 ^ (a + 2)) + X ^ (2 ^ (a + 1)) * X ^ (2 ^ (a + 1))) +
                X ^ (2 ^ (a + 2)) * X ^ (2 ^ (a + 1)) := by ring
          _ = 1 + X ^ (2 * N) := by
              rw [h1, h2, char2_add_self, char2_add_self, add_zero, add_zero]
      rw [hprod1]
      have hexp2 : X ^ (2 * N) * X ^ 2 = (X ^ (2 * N + 2) : Polynomial (ZMod 2)) := by
        rw [← pow_add]
      calc (1 + X ^ (2 * N)) * (1 + X ^ 2)
          = 1 + X ^ 2 + X ^ (2 * N) + X ^ (2 * N) * X ^ 2 := by ring
        _ = 1 + X ^ 2 + X ^ (2 * N) + X ^ (2 * N + 2) := by rw [hexp2]
    rw [hU_eq, mul_add] at hU_mul
    rw [modX_eq_iff]
    intro j hj
    have hL := congrArg (fun f : Polynomial (ZMod 2) => f.coeff j) hU_mul
    rw [coeff_add, coeff_trin_mul_X_pow, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow] at hL
    have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp hj
    rcases eq_or_lt_of_le hj_le with rfl | hjlt
    · simp only [if_pos rfl, if_neg (by omega : 2 * N ≠ 2 * N + 1),
        if_neg (by omega : 2 * N ≠ 2 * N + 2), add_zero] at hL
      exact add_right_cancel hL
    · simp only [if_neg (by omega : j ≠ 2 * N), if_neg (by omega : j ≠ 2 * N + 1),
        if_neg (by omega : j ≠ 2 * N + 2), add_zero] at hL
      exact hL
  exact ⟨hp2Nm1_eq, hdeg_2Nm1, h2N_mod⟩

lemma polyP_block_spec (a : ℕ) (ha : 1 ≤ a) :
    let N := 3 * 2 ^ (a - 1)
    (∀ r < N - 1,
      modX (N + r + 1) ((1 + X + X ^ 2) * polyP (N + r)) =
        modX (N + r + 1) ((1 + X ^ 2) ^ (r + 1)) ∧
      (polyP (N + r)).natDegree = N + r - 1) ∧
    polyP (2 * N - 1) = (1 + X + X ^ 2) ^ (2 ^ a - 1) ∧
    (polyP (2 * N - 1)).natDegree = 2 ^ (a + 1) - 2 ∧
    modX (2 * N + 1) ((1 + X + X ^ 2) * polyP (2 * N)) = modX (2 * N + 1) (1 + X ^ 2) := by
  induction a with
  | zero => omega
  | succ a ih =>
    simp only [Nat.add_sub_cancel]
    have hbase : modX (3 * 2 ^ a + 1) ((1 + X + X ^ 2) * polyP (3 * 2 ^ a)) =
        modX (3 * 2 ^ a + 1) (1 + X ^ 2) := by
      rcases eq_or_lt_of_le ha with h1 | h1
      · injection h1 with h0
        subst h0
        simpa using polyP_three_inv
      · have ih' := ih (by omega)
        rcases ih' with ⟨_, _, _, h2N⟩
        have hN_eq : 2 * (3 * 2 ^ (a - 1)) = 3 * 2 ^ a := by
          cases a with
          | zero => omega
          | succ a' => simp [Nat.pow_succ]; ring
        rwa [hN_eq] at h2N
    set N := 3 * 2 ^ a
    have hN3 : 3 ∣ N := ⟨2 ^ a, rfl⟩
    have hN_ge3 : 3 ≤ N := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
      omega
    have hrange := polyP_block_range N hN3 hN_ge3 hbase
    have hprev := hrange (N - 2) (le_refl _)
    rw [show N + (N - 2) = 2 * N - 2 from by omega] at hprev
    have hprev1 : modX (2 * (3 * 2 ^ a) - 1) ((1 + X + X ^ 2) * polyP (2 * (3 * 2 ^ a) - 2)) =
        modX (2 * (3 * 2 ^ a) - 1) ((1 + X ^ 2) ^ (3 * 2 ^ a - 2 + 1)) := by
      simpa [N, show 2 * (3 * 2 ^ a) - 2 + 1 = 2 * (3 * 2 ^ a) - 1 from by omega] using hprev.1
    have hend := polyP_block_end a hprev1 hprev.2
    exact ⟨fun r hr => hrange r (by omega), hend.1, hend.2.1, hend.2.2⟩

lemma polyP_natDegree_eq (k : ℕ) (hk : 1 ≤ k) :
    2 * (k - (polyP k).natDegree) + 1 = duration (2 * k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [polyP, natDegree_one, Nat.sub_zero, duration]
    have hne1 : (3 : ℕ) ≠ 1 := by omega
    have hne_ev : ¬ Even 3 := by decide
    have hnot : ¬ (3 ∣ 3 + 1 ∧ ∃ a : ℕ, (3 + 1) / 3 = 2 ^ a) := by omega
    rw [if_neg hne1, if_neg hne_ev, if_neg hnot]
  · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
    · simp only [polyP_two, natDegree_one, Nat.sub_zero]
      have hd : duration 5 = 5 := by
        simp only [duration]
        have h1 : (5 : ℕ) ≠ 1 := by omega
        have hne : ¬ Even 5 := by decide
        have h3 : 3 ∣ 5 + 1 ∧ ∃ a : ℕ, (5 + 1) / 3 = 2 ^ a := ⟨⟨2, rfl⟩, 1, rfl⟩
        rw [if_neg h1, if_neg hne, if_pos h3]
      rw [show 2 * 2 + 1 = 5 from rfl, hd]
    · have hex : ∃ a : ℕ, 1 ≤ a ∧ 3 * 2 ^ (a - 1) ≤ k ∧ k < 3 * 2 ^ a := by
        have hbound : ∃ b : ℕ, k < 3 * 2 ^ b := ⟨k, by
          have : k < 2 ^ k := Nat.lt_two_pow_self
          omega⟩
        let b := Nat.find hbound
        have hb : k < 3 * 2 ^ b := Nat.find_spec hbound
        have hb_pos : 1 ≤ b := by
          by_contra h0
          have hb0 : b = 0 := by omega
          rw [hb0] at hb
          omega
        refine ⟨b, hb_pos, ?_, hb⟩
        by_contra hlt
        exact Nat.find_min hbound (by omega : b - 1 < b) (by omega)
      rcases hex with ⟨a, ha, hlo, hhi⟩
      set N := 3 * 2 ^ (a - 1)
      have hspec := polyP_block_spec a ha
      dsimp only at hspec
      rcases hspec with ⟨hrange, hp2Nm1, hdeg_2Nm1, _⟩
      have hN2 : 2 * N = 3 * 2 ^ a := by
        dsimp only [N]
        cases a with
        | zero => omega
        | succ a' => simp [Nat.pow_succ]; ring
      by_cases hlast : k = 3 * 2 ^ a - 1
      · subst hlast
        have hdeg_k : (polyP (3 * 2 ^ a - 1)).natDegree = 2 ^ (a + 1) - 2 := by
          rw [← hN2]; exact hdeg_2Nm1
        have hd : duration (2 * (3 * 2 ^ a - 1) + 1) = 3 + 2 ^ (a + 1) := by
          simp only [duration]
          have h2a : 2 ≤ 2 ^ a := by
            have : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
            rw [← Nat.sub_add_cancel ha, Nat.pow_succ]; omega
          have hne1 : 2 * (3 * 2 ^ a - 1) + 1 ≠ 1 := by omega
          have hne_ev : ¬ Even (2 * (3 * 2 ^ a - 1) + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨3 * 2 ^ a - 1, by omega⟩
          have hcond : 3 ∣ 2 * (3 * 2 ^ a - 1) + 1 + 1 ∧
              ∃ b : ℕ, (2 * (3 * 2 ^ a - 1) + 1 + 1) / 3 = 2 ^ b := by
            have heq : 2 * (3 * 2 ^ a - 1) + 1 + 1 = 3 * 2 ^ (a + 1) := by
              rw [Nat.pow_succ]; omega
            rw [heq]
            exact ⟨⟨2 ^ (a + 1), rfl⟩, a + 1, Nat.mul_div_right _ (by omega)⟩
          rw [if_neg hne1, if_neg hne_ev, if_pos hcond]
          have heq : 2 * (3 * 2 ^ a - 1) + 1 + 1 = 3 * 2 ^ (a + 1) := by
            rw [Nat.pow_succ]; omega
          rw [heq, Nat.mul_div_right _ (by omega)]
        rw [hd, hdeg_k]
        have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; ring
        have h2a : 2 ≤ 2 ^ a := by
          have : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
          rw [← Nat.sub_add_cancel ha, Nat.pow_succ]; omega
        omega
      · have hr_lt : k - N < N - 1 := by omega
        have hdeg_k : (polyP k).natDegree = k - 1 := by
          have := (hrange (k - N) hr_lt).2
          rwa [show 3 * 2 ^ (a - 1) + (k - N) = k from by omega] at this
        have hd : duration (2 * k + 1) = 3 := by
          simp only [duration]
          have hne1 : 2 * k + 1 ≠ 1 := by omega
          have hne_ev : ¬ Even (2 * k + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩
          have hnot : ¬ (3 ∣ 2 * k + 1 + 1 ∧ ∃ b : ℕ, (2 * k + 1 + 1) / 3 = 2 ^ b) := by
            rintro ⟨⟨q, hq⟩, b, hb⟩
            have hq2 : 2 * (k + 1) = 3 * q := by omega
            have hqb : q = 2 ^ b := by
              rw [show 2 * k + 1 + 1 = 3 * q from by omega, Nat.mul_div_right _ (by omega)] at hb
              exact hb
            subst hqb
            have hb_pos : 1 ≤ b := by
              by_contra hb0
              have hb0' : b = 0 := by omega
              rw [hb0'] at hq2
              omega
            have hkp1 : k + 1 = 3 * 2 ^ (b - 1) := by
              have hbpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
                cases b with
                | zero => omega
                | succ b' => simp [Nat.pow_succ]; ring
              omega
            have hle_b : b ≤ a := by
              by_contra hgt
              have hle : a + 1 ≤ b := by omega
              have hpow : 2 ^ a ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have hge_b : a ≤ b - 1 := by
              by_contra hlt
              have hle : b - 1 ≤ a - 1 := by omega
              have hpow : 2 ^ (b - 1) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) hle
              omega
            omega
          rw [if_neg hne1, if_neg hne_ev, if_neg hnot]
        rw [hd, hdeg_k]
        omega

/-! ### State machine simulation of `word` -/

noncomputable def stateStep (st : ℕ × Polynomial (ZMod 2)) : ℕ × Polynomial (ZMod 2) :=
  let (m, Q) := st
  let Q' := modX (m + 1) ((1 + X) * Q)
  let m' := if m % 2 = 1 ∧ Q.coeff m = 0 then m else m + 1
  (m', Q')

noncomputable def stateSeq (t : ℕ) : ℕ × Polynomial (ZMod 2) :=
  stateStep^[t] (1, 1)

lemma stateSeq_valid (t : ℕ) :
    0 < (stateSeq t).1 ∧ (stateSeq t).2.coeff 0 = 1 ∧
      ((stateSeq t).1 % 2 = 0 → (stateSeq t).2.coeff (stateSeq t).1 = 0) := by
  induction t with
  | zero => simp [stateSeq]
  | succ t ih =>
    rcases ih with ⟨hm, h0, hev⟩
    rw [stateSeq, Function.iterate_succ_apply']
    change let st := stateSeq t
      0 < (stateStep st).1 ∧ (stateStep st).2.coeff 0 = 1 ∧
        ((stateStep st).1 % 2 = 0 → (stateStep st).2.coeff (stateStep st).1 = 0)
    dsimp only [stateStep]
    refine ⟨by split_ifs <;> omega, ?_, ?_⟩
    · rw [coeff_modX, if_pos (by omega)]
      simp [h0]
    · intro hm'
      by_cases hcond2 : (stateSeq t).1 % 2 = 1 ∧ (stateSeq t).2.coeff (stateSeq t).1 = 0
      · simp [hcond2] at hm'
      · simp [hcond2, coeff_modX]

lemma word_succ_eq_decode (t : ℕ) :
    word (t + 1) = decode (stateSeq t).1 (stateSeq t).2 := by
  induction t with
  | zero =>
    simp [word, describe, scanRuns, stateSeq, decode, revDecodeAux, coeff_one]
  | succ t ih =>
    rw [word, ih]
    rcases stateSeq_valid t with ⟨hm, h0, hev⟩
    have hdesc := describe_decode hm h0 hev
    dsimp only at hdesc
    conv_rhs => rw [stateSeq, Function.iterate_succ_apply']
    exact hdesc

lemma word_succ_length (t : ℕ) :
    (word (t + 1)).length = 2 * (stateSeq t).1 := by
  rw [word_succ_eq_decode, decode_length]

lemma stateSeq_even_step {t k : ℕ} (hk : 1 ≤ k)
    (hst : stateSeq t = (2 * k, (polyP k).comp (X ^ 2))) :
    stateSeq (t + 1) = (2 * k + 1, (1 + X) * (polyP k).comp (X ^ 2)) := by
  rw [stateSeq, Function.iterate_succ_apply']
  change stateStep (stateSeq t) = _
  rw [hst]
  dsimp only [stateStep]
  have hnot : ¬ ((2 * k) % 2 = 1 ∧ ((polyP k).comp (X ^ 2)).coeff (2 * k) = 0) := by omega
  rw [if_neg hnot]
  congr 1
  have hdeg_p : (polyP k).natDegree ≤ k - 1 := by
    have := polyP_natDegree_lt k hk; omega
  have hdeg_comp : ((polyP k).comp (X ^ 2)).natDegree ≤ 2 * (k - 1) := by
    calc ((polyP k).comp (X ^ 2)).natDegree
        ≤ (polyP k).natDegree * (X ^ 2 : Polynomial (ZMod 2)).natDegree := natDegree_comp_le
      _ ≤ (k - 1) * 2 := Nat.mul_le_mul hdeg_p (by compute_degree!)
      _ = 2 * (k - 1) := by ring
  have hdeg_mul : ((1 + X) * (polyP k).comp (X ^ 2)).natDegree < 2 * k + 1 := by
    calc ((1 + X) * (polyP k).comp (X ^ 2)).natDegree
        ≤ (1 + X : Polynomial (ZMod 2)).natDegree + ((polyP k).comp (X ^ 2)).natDegree :=
          natDegree_mul_le
      _ ≤ 1 + 2 * (k - 1) := Nat.add_le_add (by rw [add_comm]; compute_degree!) hdeg_comp
      _ < 2 * k + 1 := by omega
  exact modX_of_natDegree_lt (Or.inr hdeg_mul)

lemma stateSeq_odd_run {t k : ℕ} (hk : 1 ≤ k)
    (hst : stateSeq t = (2 * k + 1, (1 + X) * (polyP k).comp (X ^ 2))) :
    let d := duration (2 * k + 1)
    (∀ j < d, stateSeq (t + j) = (2 * k + 1, (1 + X) ^ (j + 1) * (polyP k).comp (X ^ 2))) ∧
    stateSeq (t + d) = (2 * (k + 1), (polyP (k + 1)).comp (X ^ 2)) := by
  set d := duration (2 * k + 1)
  have hd_eq : 2 * (k - (polyP k).natDegree) + 1 = d := polyP_natDegree_eq k hk
  have hp_ne : polyP k ≠ 0 := polyP_ne_zero k hk
  have hp_deg_lt : (polyP k).natDegree < k := polyP_natDegree_lt k hk
  have hcomp_ne : (polyP k).comp (X ^ 2) ≠ 0 := by
    intro h0
    have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 0) h0
    rw [coeff_zero, coeff_comp_X_sq] at this
    simp [polyP_coeff_zero k hk] at this
  have hcomp_deg : ((polyP k).comp (X ^ 2)).natDegree = 2 * (polyP k).natDegree := by
    rw [natDegree_comp, natDegree_X_pow]
    ring
  have h1x_monic : (1 + X : Polynomial (ZMod 2)).Monic := by
    rw [add_comm]; exact monic_X_add_C 1
  have h1x_deg : (1 + X : Polynomial (ZMod 2)).natDegree = 1 := by
    rw [add_comm]; exact natDegree_X_add_C 1
  have hpow_deg : ∀ s : ℕ,
      ((1 + X) ^ (s + 1) * (polyP k).comp (X ^ 2)).natDegree =
        s + 1 + 2 * (polyP k).natDegree := by
    intro s
    rw [(h1x_monic.pow _).natDegree_mul' hcomp_ne,
      h1x_monic.natDegree_pow, h1x_deg, hcomp_deg]
    ring
  have hpow_lead : ∀ s : ℕ,
      ((1 + X) ^ (s + 1) * (polyP k).comp (X ^ 2)).coeff (s + 1 + 2 * (polyP k).natDegree) = 1 := by
    intro s
    have hne : (1 + X) ^ (s + 1) * (polyP k).comp (X ^ 2) ≠ 0 :=
      mul_ne_zero (h1x_monic.pow _).ne_zero hcomp_ne
    have hl : ((1 + X) ^ (s + 1) * (polyP k).comp (X ^ 2)).leadingCoeff = 1 := by
      rcases zmod2_cases ((1 + X) ^ (s + 1) * (polyP k).comp (X ^ 2)).leadingCoeff with h | h
      · exfalso; exact leadingCoeff_eq_zero.mp h |> hne
      · exact h
    simpa [leadingCoeff, hpow_deg s] using hl
  have hrun : ∀ j < d,
      stateSeq (t + j) = (2 * k + 1, (1 + X) ^ (j + 1) * (polyP k).comp (X ^ 2)) := by
    intro j hj
    induction j with
    | zero => simpa using hst
    | succ j ih =>
      have ih' := ih (by omega)
      rw [← add_assoc, stateSeq, Function.iterate_succ_apply']
      change stateStep (stateSeq (t + j)) = _
      rw [ih']
      dsimp only [stateStep]
      have hdeg_lt : j + 1 + 2 * (polyP k).natDegree < 2 * k + 1 := by omega
      have hc0 : ((1 + X) ^ (j + 1) * (polyP k).comp (X ^ 2)).coeff (2 * k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hpow_deg]; exact hdeg_lt)
      have hcond : (2 * k + 1) % 2 = 1 ∧
          ((1 + X) ^ (j + 1) * (polyP k).comp (X ^ 2)).coeff (2 * k + 1) = 0 :=
        ⟨by omega, hc0⟩
      rw [if_pos hcond]
      congr 1
      have hdeg_next : ((1 + X) * ((1 + X) ^ (j + 1) * (polyP k).comp (X ^ 2))).natDegree <
          2 * k + 2 := by
        rw [← mul_assoc, ← pow_succ', hpow_deg (j + 1)]
        omega
      rw [modX_of_natDegree_lt (Or.inr hdeg_next), ← mul_assoc, ← pow_succ']
  refine ⟨hrun, ?_⟩
  have hd_pos : 0 < d := by omega
  have hlast := hrun (d - 1) (by omega)
  rw [show t + d = (t + (d - 1)) + 1 from by omega, stateSeq, Function.iterate_succ_apply']
  change stateStep (stateSeq (t + (d - 1))) = _
  rw [hlast]
  dsimp only [stateStep]
  have hdeg_eq : (d - 1) + 1 + 2 * (polyP k).natDegree = 2 * k + 1 := by omega
  have hc1 : ((1 + X) ^ ((d - 1) + 1) * (polyP k).comp (X ^ 2)).coeff (2 * k + 1) = 1 := by
    simpa [hdeg_eq] using hpow_lead (d - 1)
  have hnot : ¬ ((2 * k + 1) % 2 = 1 ∧
      ((1 + X) ^ ((d - 1) + 1) * (polyP k).comp (X ^ 2)).coeff (2 * k + 1) = 0) := by
    simp [hc1]
  rw [if_neg hnot, Prod.mk.injEq]
  refine ⟨by omega, ?_⟩
  have hexp : (d - 1) + 1 + 1 = 2 * (k - (polyP k).natDegree + 1) := by
    rw [← hd_eq]; omega
  rw [← mul_assoc, ← pow_succ', hexp, pow_mul, one_add_X_pow_two]
  have hcomp_mul : (1 + X ^ 2) ^ (k - (polyP k).natDegree + 1) * (polyP k).comp (X ^ 2) =
      ((1 + X) ^ (k - (polyP k).natDegree + 1) * polyP k).comp (X ^ 2) := by
    rw [mul_comp, pow_comp, add_comp, one_comp, X_comp]
  have hpk1 : polyP (k + 1) =
      modX (k + 1) ((1 + X) ^ (k - (polyP k).natDegree + 1) * polyP k) :=
    polyP_succ k hk
  have hdeg_rhs : ((polyP (k + 1)).comp (X ^ 2)).natDegree < 2 * k + 2 := by
    have hlt := polyP_natDegree_lt (k + 1) (by omega)
    calc ((polyP (k + 1)).comp (X ^ 2)).natDegree
        ≤ (polyP (k + 1)).natDegree * (X ^ 2 : Polynomial (ZMod 2)).natDegree := natDegree_comp_le
      _ ≤ k * 2 := Nat.mul_le_mul (by omega) (by compute_degree!)
      _ < 2 * k + 2 := by omega
  rw [hcomp_mul]
  conv_rhs => rw [← modX_of_natDegree_lt (Or.inr hdeg_rhs)]
  rw [hpk1, modX_eq_iff]
  intro j hj
  rw [coeff_comp_X_sq, coeff_comp_X_sq]
  split_ifs with hj_ev
  · have hj2 : j / 2 < k + 1 := by omega
    rw [coeff_modX, if_pos hj2]
  · rfl

noncomputable def startOf : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 1 => startOf m + duration m

lemma stateSeq_at_startOf (m : ℕ) (hm : 1 ≤ m) :
    (∀ j < duration m, (stateSeq (startOf m + j)).1 = m) ∧
    (stateSeq (startOf m + duration m)).1 = m + 1 ∧
    (∀ k : ℕ, m = 2 * k → 1 ≤ k →
      stateSeq (startOf m) = (2 * k, (polyP k).comp (X ^ 2))) ∧
    (∀ k : ℕ, m = 2 * k + 1 → 1 ≤ k →
      stateSeq (startOf m) = (2 * k + 1, (1 + X) * (polyP k).comp (X ^ 2))) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hd1 : duration 1 = 2 := by simp [duration]
      have hs0 : stateSeq 0 = (1, 1) := rfl
      have hs1 : stateSeq 1 = (1, 1 + X) := by
        rw [stateSeq, Function.iterate_one]
        dsimp only [stateStep]
        have hcond : (1 : ℕ) % 2 = 1 ∧ (1 : Polynomial (ZMod 2)).coeff 1 = 0 := by
          simp [coeff_one]
        rw [if_pos hcond]
        congr 1
        rw [mul_one, modX_of_natDegree_lt (Or.inr (by rw [add_comm]; compute_degree!))]
      have hs2 : stateSeq 2 = (2, 1) := by
        rw [stateSeq, Function.iterate_succ_apply']
        change stateStep (stateSeq 1) = (2, 1)
        rw [hs1]
        dsimp only [stateStep]
        have hnot : ¬ ((1 : ℕ) % 2 = 1 ∧ (1 + X : Polynomial (ZMod 2)).coeff 1 = 0) := by
          intro ⟨_, h⟩
          simp [coeff_one, coeff_X] at h
        rw [if_neg hnot]
        congr 1
        rw [← sq, one_add_X_pow_two]
        conv_rhs => rw [← modX_one (by omega : 0 < 2)]
        rw [modX_eq_iff]
        intro j hj
        interval_cases j <;> simp [coeff_one, coeff_X_pow]
      refine ⟨fun j hj => ?_, ?_, fun k hk _ => by omega, fun k hk _ => by omega⟩
      · rw [hd1] at hj
        interval_cases j
        · simp [startOf, hs0]
        · simp [startOf, hs1]
      · simp [startOf, hd1, hs2]
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : 1 ≤ k := by omega
        have hm_eq : k + k = 2 * k := by ring
        rw [hm_eq]
        have hst : stateSeq (startOf (2 * k)) = (2 * k, (polyP k).comp (X ^ 2)) := by
          rcases eq_or_lt_of_le hk with rfl | hk2
          · have : startOf 2 = 2 := by simp [startOf, duration]
            rw [this]
            have hs2 : stateSeq 2 = (2, 1) := by
              have hs1 : stateSeq 1 = (1, 1 + X) := by
                rw [stateSeq, Function.iterate_one]
                dsimp only [stateStep]
                rw [if_pos (by simp [coeff_one])]
                congr 1
                rw [mul_one, modX_of_natDegree_lt (Or.inr (by rw [add_comm]; compute_degree!))]
              rw [stateSeq, Function.iterate_succ_apply']
              change stateStep (stateSeq 1) = (2, 1)
              rw [hs1]
              dsimp only [stateStep]
              have hnot : ¬ ((1 : ℕ) % 2 = 1 ∧ (1 + X : Polynomial (ZMod 2)).coeff 1 = 0) := by
                intro ⟨_, h⟩
                simp [coeff_one, coeff_X] at h
              rw [if_neg hnot]
              congr 1
              rw [← sq, one_add_X_pow_two]
              conv_rhs => rw [← modX_one (by omega : 0 < 2)]
              rw [modX_eq_iff]
              intro j hj
              interval_cases j <;> simp [coeff_one, coeff_X_pow]
            simpa [polyP] using hs2
          · have ih_prev := ih (2 * k - 1) (by omega) (by omega)
            have hk1 : 1 ≤ k - 1 := by omega
            have hodd_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
            have hst_prev := ih_prev.2.2.2 (k - 1) hodd_eq hk1
            have hrun := stateSeq_odd_run hk1 hst_prev
            have hstart : startOf (2 * k) = startOf (2 * k - 1) + duration (2 * k - 1) := by
              rw [show 2 * k = (2 * k - 1) + 1 from by omega]
              simp [startOf, show 2 * k - 1 ≠ 0 from by omega]
            rw [hstart]
            simpa [hodd_eq, show k - 1 + 1 = k from by omega] using hrun.2
        have hd : duration (2 * k) = 1 := by
          simp only [duration]
          have hne1 : 2 * k ≠ 1 := by omega
          have hev : Even (2 * k) := ⟨k, by ring⟩
          simp [hne1, hev]
        have hnext := stateSeq_even_step hk hst
        refine ⟨fun j hj => ?_, ?_, fun k' hk' _ => ?_, fun k' hk' _ => by omega⟩
        · rw [hd] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          simp [hst]
        · rw [hd, hnext]
        · have : k' = k := by omega
          subst this
          exact hst
      · have hk : 1 ≤ k := by omega
        have ih_prev := ih (2 * k) (by omega) (by omega)
        have hst_prev := ih_prev.2.2.1 k rfl hk
        have hnext := stateSeq_even_step hk hst_prev
        have hstart : startOf (2 * k + 1) = startOf (2 * k) + duration (2 * k) := by
          simp [startOf, show 2 * k ≠ 0 from by omega]
        have hd_ev : duration (2 * k) = 1 := by
          simp only [duration]
          have hne1 : 2 * k ≠ 1 := by omega
          have hev : Even (2 * k) := ⟨k, by ring⟩
          simp [hne1, hev]
        have hst : stateSeq (startOf (2 * k + 1)) = (2 * k + 1, (1 + X) * (polyP k).comp (X ^ 2)) := by
          rw [hstart, hd_ev, hnext]
        have hrun := stateSeq_odd_run hk hst
        refine ⟨fun j hj => ?_, ?_, fun k' hk' _ => by omega, fun k' hk' _ => ?_⟩
        · rw [hrun.1 j hj]
        · rw [hrun.2]; ring
        · have : k' = k := by omega
          subst this
          exact hst

lemma duration_pos (m : ℕ) (hm : 1 ≤ m) : 0 < duration m := by
  simp only [duration]
  split_ifs <;> omega

lemma stateSeq_monotone : Monotone (fun t => (stateSeq t).1) := by
  apply monotone_nat_of_le_succ
  intro t
  conv_rhs => rw [stateSeq, Function.iterate_succ_apply']
  change (stateSeq t).1 ≤ (stateStep (stateSeq t)).1
  dsimp only [stateStep]
  split_ifs <;> omega

end OMA.P_oeis_a045999

theorem OMA.solution : type_of% @OMA.S_oeis_a045999.main := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    rw [OMA.P_oeis_a045999.word_succ_length, OMA.P_oeis_a045999.word_succ_length]
    exact Nat.mul_le_mul_left 2 (OMA.P_oeis_a045999.stateSeq_monotone hab)
  · intro t
    refine ⟨(OMA.P_oeis_a045999.stateSeq t).1,
      (OMA.P_oeis_a045999.stateSeq_valid t).1,
      OMA.P_oeis_a045999.word_succ_length t⟩
  · intro m hm
    refine ⟨OMA.P_oeis_a045999.startOf m, fun t => ?_⟩
    rw [OMA.P_oeis_a045999.word_succ_length]
    constructor
    · intro hlen
      have hm_eq : (OMA.P_oeis_a045999.stateSeq t).1 = m := by omega
      have hspec := OMA.P_oeis_a045999.stateSeq_at_startOf m hm
      constructor
      · by_contra hlt
        have ht_lt : t < OMA.P_oeis_a045999.startOf m := by omega
        rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨m', rfl⟩
        rw [Nat.succ_eq_add_one] at ht_lt hm_eq
        have hm'_pos : 1 ≤ m' := by
          by_contra hm0
          have hm0' : m' = 0 := by omega
          subst hm0'
          simp [OMA.P_oeis_a045999.startOf] at ht_lt
        have hprev := OMA.P_oeis_a045999.stateSeq_at_startOf m' hm'_pos
        have hstart_eq : OMA.P_oeis_a045999.startOf (m' + 1) =
            OMA.P_oeis_a045999.startOf m' + OMA.S_oeis_a045999.duration m' := by
          simp [OMA.P_oeis_a045999.startOf, show m' ≠ 0 from by omega]
        have hd_pos := OMA.P_oeis_a045999.duration_pos m' hm'_pos
        have hle_t : t ≤ OMA.P_oeis_a045999.startOf m' + (OMA.S_oeis_a045999.duration m' - 1) := by
          omega
        have hmono := OMA.P_oeis_a045999.stateSeq_monotone hle_t
        dsimp only at hmono
        have hval := hprev.1 (OMA.S_oeis_a045999.duration m' - 1) (by omega)
        omega
      · by_contra hge
        have hmono := OMA.P_oeis_a045999.stateSeq_monotone
          (by omega : OMA.P_oeis_a045999.startOf m + OMA.S_oeis_a045999.duration m ≤ t)
        dsimp only at hmono
        rw [hspec.2.1] at hmono
        omega
    · rintro ⟨hlo, hhi⟩
      have hspec := OMA.P_oeis_a045999.stateSeq_at_startOf m hm
      have hval := hspec.1 (t - OMA.P_oeis_a045999.startOf m) (by omega)
      rw [Nat.add_sub_of_le hlo] at hval
      rw [hval]
