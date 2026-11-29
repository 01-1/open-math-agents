import OMAStatements.S_oeis_a369653
import Mathlib.Data.ZMod.Basic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a369653_Proof

open OMA.S_oeis_a369653 Finset Filter

private lemma primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma primeAt_zero : primeAt 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by
    simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  have h2 := Nat.nth_count Nat.prime_two
  rw [h] at h2
  exact h2

private lemma primeAt_one : primeAt 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by
    simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]
  have h3 := Nat.nth_count Nat.prime_three
  rw [h] at h3
  exact h3

private lemma three_lt_primeAt {i : ℕ} (hi : 2 ≤ i) : 3 < primeAt i := by
  rw [← primeAt_one]
  exact primeAt_strictMono (by omega)

private lemma primeAt_zmod3_ne_zero {i : ℕ} (hi : 2 ≤ i) : (primeAt i : ZMod 3) ≠ 0 := by
  intro h
  have hdvd : 3 ∣ primeAt i := (ZMod.natCast_eq_zero_iff (primeAt i) 3).mp h
  have hlt := three_lt_primeAt hi
  rcases (primeAt_prime i).eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega

private lemma jet_eq_prepend (i n : ℕ) :
    jet i n = prepend (primeAt i) (n % primeAt i) (jet (i + 1) (n / primeAt i)) := by
  by_cases hn : n = 0
  · subst hn
    conv_lhs => rw [jet]
    conv_rhs => rw [jet]
    simp [prepend]
  · conv_lhs => rw [jet]
    simp [hn]

private lemma jet_fst_zmod3_ne_zero : ∀ m i, 2 ≤ i → ((jet i m).1 : ZMod 3) ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    by_cases hm : m = 0
    · subst hm
      rw [jet]
      simp
    · rw [jet_eq_prepend]
      simp only [prepend, Nat.cast_mul, Nat.cast_pow]
      exact mul_ne_zero
        (pow_ne_zero _ (primeAt_zmod3_ne_zero hi))
        (ih (m / primeAt i) (Nat.div_lt_self (by omega) (primeAt_prime i).one_lt) (i + 1) (by omega))

private lemma zmod3_sq_eq_one {x : ZMod 3} (hx : x ≠ 0) : x * x = 1 := by
  revert x hx
  decide

private lemma zmod3_pow_mul_self {x : ZMod 3} (hx : x ≠ 0) (k : ℕ) : x ^ k * x ^ k = 1 := by
  rw [← mul_pow, zmod3_sq_eq_one hx, one_pow]

private noncomputable def ratio (i m : ℕ) : ZMod 3 :=
  ((jet i m).2 : ZMod 3) * ((jet i m).1 : ZMod 3)

private lemma ratio_eq {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    ratio i m = ((m % primeAt i : ℕ) : ZMod 3) * (primeAt i : ZMod 3) +
      ratio (i + 1) (m / primeAt i) := by
  unfold ratio
  rw [jet_eq_prepend]
  set p := primeAt i
  set e := m % p
  set q := m / p
  set a := (jet (i + 1) q).1
  set b := (jet (i + 1) q).2
  have hp : (p : ZMod 3) ≠ 0 := primeAt_zmod3_ne_zero hi
  have ha : (a : ZMod 3) ≠ 0 := jet_fst_zmod3_ne_zero q (i + 1) (by omega)
  cases e with
  | zero =>
    simp [prepend, a, b]
  | succ e' =>
    simp only [prepend, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_succ, pow_succ]
    have hcalc :
        (((e' : ZMod 3) + 1) * (p : ZMod 3) ^ e' * (a : ZMod 3) +
          (p : ZMod 3) ^ e' * (p : ZMod 3) * (b : ZMod 3)) *
        ((p : ZMod 3) ^ e' * (p : ZMod 3) * (a : ZMod 3)) =
        ((e' : ZMod 3) + 1) * (p : ZMod 3) * ((p : ZMod 3) ^ e' * (p : ZMod 3) ^ e') *
          ((a : ZMod 3) * (a : ZMod 3)) +
        ((p : ZMod 3) ^ e' * (p : ZMod 3) ^ e') * ((p : ZMod 3) * (p : ZMod 3)) *
          ((b : ZMod 3) * (a : ZMod 3)) := by ring
    change (((e' : ZMod 3) + 1) * (p : ZMod 3) ^ e' * (a : ZMod 3) +
          (p : ZMod 3) ^ e' * (p : ZMod 3) * (b : ZMod 3)) *
        ((p : ZMod 3) ^ e' * (p : ZMod 3) * (a : ZMod 3)) =
        ((e' : ZMod 3) + 1) * (p : ZMod 3) + (b : ZMod 3) * (a : ZMod 3)
    rw [hcalc, zmod3_pow_mul_self hp, zmod3_sq_eq_one ha, zmod3_sq_eq_one hp]
    ring

private lemma jet_zero_six_mul_add (m s : ℕ) (hs : s < 6) :
    jet 0 (6 * m + s) = prepend 2 (s % 2) (prepend 3 (s / 2) (jet 2 m)) := by
  rw [jet_eq_prepend, primeAt_zero, jet_eq_prepend, primeAt_one]
  have h1 : (6 * m + s) % 2 = s % 2 := by omega
  have h2 : (6 * m + s) / 2 = 3 * m + s / 2 := by omega
  have h3 : (3 * m + s / 2) % 3 = s / 2 := by omega
  have h4 : (3 * m + s / 2) / 3 = m := by omega
  rw [h1, h2, h3, h4]

private lemma dvd_three_iff_zmod3 (n : ℕ) : 3 ∣ n ↔ (n : ZMod 3) = 0 :=
  (ZMod.natCast_eq_zero_iff n 3).symm

private lemma zmod3_cases (a b : ZMod 3) (ha : a ≠ 0) :
    (b = 0 ↔ b * a = 0) ∧
    (a + 2 * b = 0 ↔ b * a = 1) ∧
    (a + 3 * b ≠ 0) ∧
    (3 * a + 2 * (a + 3 * b) ≠ 0) ∧
    (6 * a + 9 * b = 0) ∧
    (9 * a + 2 * (6 * a + 9 * b) = 0) := by
  revert a b ha
  decide

private lemma sum_six_characteristic (m : ℕ) :
    ∑ s ∈ range 6, characteristic (6 * m + s) =
      (if ratio 2 m = 0 then (1 : ℝ) else 0) +
      (if ratio 2 m = 1 then (1 : ℝ) else 0) + 2 := by
  have ha : ((jet 2 m).1 : ZMod 3) ≠ 0 := jet_fst_zmod3_ne_zero m 2 le_rfl
  have hc := zmod3_cases ((jet 2 m).1 : ZMod 3) ((jet 2 m).2 : ZMod 3) ha
  have h0 : 3 ∣ (jet 0 (6 * m + 0)).2 ↔ ratio 2 m = 0 := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 0 (by omega)]
    norm_num [prepend, ratio]
    intro h
    exact absurd h ha
  have h1 : 3 ∣ (jet 0 (6 * m + 1)).2 ↔ ratio 2 m = 1 := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 1 (by omega)]
    norm_num [prepend, ratio]
    exact hc.2.1
  have h2 : ¬ (3 ∣ (jet 0 (6 * m + 2)).2) := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 2 (by omega)]
    norm_num [prepend]
    exact hc.2.2.1
  have h3 : ¬ (3 ∣ (jet 0 (6 * m + 3)).2) := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 3 (by omega)]
    norm_num [prepend]
    exact hc.2.2.2.1
  have h4 : 3 ∣ (jet 0 (6 * m + 4)).2 := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 4 (by omega)]
    norm_num [prepend]
    exact hc.2.2.2.2.1
  have h5 : 3 ∣ (jet 0 (6 * m + 5)).2 := by
    rw [dvd_three_iff_zmod3, jet_zero_six_mul_add m 5 (by omega)]
    norm_num [prepend]
    exact hc.2.2.2.2.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, characteristic,
    h0, h1, h2, h3, h4, h5, if_true, if_false]
  ring

private noncomputable def P (i k : ℕ) : ℕ :=
  ∏ j ∈ range k, primeAt (i + j)

private lemma P_zero (i : ℕ) : P i 0 = 1 := by
  simp [P]

private lemma P_succ (i k : ℕ) : P i (k + 1) = primeAt i * P (i + 1) k := by
  unfold P
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show i + (j + 1) = (i + 1) + j by omega]

private lemma two_pow_le_P (i k : ℕ) : 2 ^ k ≤ P i k := by
  induction k generalizing i with
  | zero => simp [P_zero]
  | succ k ih =>
    rw [P_succ, pow_succ']
    exact Nat.mul_le_mul (primeAt_prime i).two_le (ih (i + 1))

private lemma P_pos (i k : ℕ) : 0 < P i k :=
  lt_of_lt_of_le (by positivity) (two_pow_le_P i k)

private noncomputable def cnt (i k base : ℕ) (r : ZMod 3) : ℕ :=
  ∑ t ∈ range (P i k), if ratio i (base * P i k + t) = r then 1 else 0

private lemma sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ r : ZMod 3, f r = f 0 + f 1 + f 2 := by
  exact Fin.sum_univ_three f

private lemma cnt_sum_eq_P (i k base : ℕ) :
    cnt i k base 0 + cnt i k base 1 + cnt i k base 2 = P i k := by
  have hsum : ∑ r : ZMod 3, cnt i k base r = P i k := by
    unfold cnt
    rw [Finset.sum_comm]
    simp
  rw [sum_zmod3] at hsum
  exact hsum

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (p q : ℕ) (f : ℕ → α) :
    ∑ t ∈ range (p * q), f t = ∑ e ∈ range p, ∑ u ∈ range q, f (e + p * u) := by
  rw [Finset.sum_comm]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [add_comm]

private lemma cnt_succ {i : ℕ} (hi : 2 ≤ i) (k base : ℕ) (r : ZMod 3) :
    cnt i (k + 1) base r =
      ∑ e ∈ range (primeAt i), cnt (i + 1) k base (r - (e : ZMod 3) * (primeAt i : ZMod 3)) := by
  unfold cnt
  rw [P_succ, sum_range_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  refine Finset.sum_congr rfl fun u _ => ?_
  have harg : base * (primeAt i * P (i + 1) k) + (e + primeAt i * u) =
      e + primeAt i * (base * P (i + 1) k + u) := by ring
  rw [harg, ratio_eq hi]
  have hmod : (e + primeAt i * (base * P (i + 1) k + u)) % primeAt i = e := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hdiv : (e + primeAt i * (base * P (i + 1) k + u)) / primeAt i = base * P (i + 1) k + u := by
    rw [Nat.add_mul_div_left _ _ (primeAt_prime i).pos, Nat.div_eq_of_lt he, zero_add]
  rw [hmod, hdiv]
  have heq : ((e : ZMod 3) * (primeAt i : ZMod 3) + ratio (i + 1) (base * P (i + 1) k + u) = r) ↔
      (ratio (i + 1) (base * P (i + 1) k + u) = r - (e : ZMod 3) * (primeAt i : ZMod 3)) := by
    constructor <;> intro h <;> linear_combination h
  simp [heq]

private lemma sum_three_zmod3 (f : ZMod 3 → ℕ) (p r : ZMod 3) (hp : p ≠ 0) :
    f (r - 0 * p) + f (r - 1 * p) + f (r - 2 * p) = f 0 + f 1 + f 2 := by
  have hp2 : p * p = 1 := zmod3_sq_eq_one hp
  let e : ZMod 3 ≃ ZMod 3 :=
    { toFun := fun x => r - x * p
      invFun := fun y => (r - y) * p
      left_inv := fun x => by
        calc (r - (r - x * p)) * p = x * (p * p) := by ring
          _ = x := by rw [hp2, mul_one]
      right_inv := fun y => by
        calc r - (r - y) * p * p = r - (r - y) * (p * p) := by ring
          _ = y := by rw [hp2, mul_one]; ring }
  have hsum : ∑ x : ZMod 3, f (e x) = ∑ y : ZMod 3, f y :=
    Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [sum_zmod3, sum_zmod3] at hsum
  exact hsum

private lemma zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide

private lemma sum_three_mul_zmod3 (f : ZMod 3 → ℕ) (p r : ZMod 3) (hp : p ≠ 0) (d : ℕ) :
    ∑ e ∈ range (3 * d), f (r - (e : ZMod 3) * p) = d * (f 0 + f 1 + f 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 3 * (d + 1) = 3 * d + 3 by omega, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zmod3_three_eq_zero, zero_mul]
    simp only [Nat.cast_zero, Nat.cast_one]
    have hstep := sum_three_zmod3 f p r hp
    linarith

private lemma cnt_balance :
    ∀ k i, 2 ≤ i → ∀ (base : ℕ) (r1 r2 : ZMod 3),
      |(cnt i k base r1 : ℤ) - (cnt i k base r2 : ℤ)| ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro i _ base r1 r2
    unfold cnt
    rw [P_zero]
    simp only [Finset.sum_range_one]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i hi base r1 r2
    set p := primeAt i
    have hp : (p : ZMod 3) ≠ 0 := primeAt_zmod3_ne_zero hi
    have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := by
        intro h0
        exact hp ((ZMod.natCast_eq_zero_iff p 3).mpr (Nat.dvd_of_mod_eq_zero h0))
      omega
    set d := p / 3
    set f : ZMod 3 → ℕ := cnt (i + 1) k base
    have hih : ∀ x y : ZMod 3, |(f x : ℤ) - (f y : ℤ)| ≤ 1 := ih (i + 1) (by omega) base
    rcases hp_mod with hs1 | hs2
    · have hp_eq : p = 3 * d + 1 := by omega
      have hS : ∀ r : ZMod 3, cnt i (k + 1) base r = d * (f 0 + f 1 + f 2) + f r := by
        intro r
        rw [cnt_succ hi k base r]
        change ∑ e ∈ range p, f (r - (e : ZMod 3) * (p : ZMod 3)) = _
        have hrange : range p = range (3 * d + 1) := congrArg range hp_eq
        rw [hrange, Finset.sum_range_succ, sum_three_mul_zmod3 f (p : ZMod 3) r hp d]
        simp [zmod3_three_eq_zero]
      rw [hS r1, hS r2]
      push_cast
      have hdiff : ((d : ℤ) * ((f 0 : ℤ) + f 1 + f 2) + f r1) -
          ((d : ℤ) * ((f 0 : ℤ) + f 1 + f 2) + f r2) = (f r1 : ℤ) - (f r2 : ℤ) := by ring
      rw [hdiff]
      exact hih r1 r2
    · have hp_eq : p = 3 * d + 2 := by omega
      have hS : ∀ r : ZMod 3,
          cnt i (k + 1) base r + f (r - 2 * (p : ZMod 3)) = (d + 1) * (f 0 + f 1 + f 2) := by
        intro r
        rw [cnt_succ hi k base r]
        change (∑ e ∈ range p, f (r - (e : ZMod 3) * (p : ZMod 3))) + _ = _
        have hrange : range p = range (3 * d + 2) := congrArg range hp_eq
        rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ,
          sum_three_mul_zmod3 f (p : ZMod 3) r hp d]
        have hstep := sum_three_zmod3 f (p : ZMod 3) r hp
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zmod3_three_eq_zero,
          zero_mul, zero_add] at hstep ⊢
        simp only [sub_zero, one_mul] at hstep ⊢
        linarith
      have h1 := hS r1
      have h2 := hS r2
      have hdiff : (cnt i (k + 1) base r1 : ℤ) - (cnt i (k + 1) base r2 : ℤ) =
          (f (r2 - 2 * (p : ZMod 3)) : ℤ) - (f (r1 - 2 * (p : ZMod 3)) : ℤ) := by omega
      rw [hdiff]
      exact hih _ _

private lemma cnt_three_mul_bound (k base : ℕ) :
    |3 * (cnt 2 k base 2 : ℤ) - (P 2 k : ℤ)| ≤ 2 := by
  have hsum := cnt_sum_eq_P 2 k base
  have h0 := abs_le.mp (cnt_balance k 2 le_rfl base 2 0)
  have h1 := abs_le.mp (cnt_balance k 2 le_rfl base 2 1)
  rw [abs_le]
  constructor <;> omega

private lemma block_sum_bound (k base : ℕ) :
    |(∑ t ∈ range (6 * P 2 k), characteristic (base * (6 * P 2 k) + t)) -
      (4 / 9 : ℝ) * (6 * P 2 k : ℕ)| ≤ 2 / 3 := by
  set M := P 2 k
  have hsplit : ∑ t ∈ range (6 * M), characteristic (base * (6 * M) + t) =
      ∑ u ∈ range M, ∑ s ∈ range 6, characteristic (6 * (base * M + u) + s) := by
    rw [sum_range_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ring
  rw [hsplit]
  have hinner : ∀ u ∈ range M,
      ∑ s ∈ range 6, characteristic (6 * (base * M + u) + s) =
        (if ratio 2 (base * M + u) = 0 then (1 : ℝ) else 0) +
        (if ratio 2 (base * M + u) = 1 then (1 : ℝ) else 0) + 2 :=
    fun u _ => sum_six_characteristic (base * M + u)
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hc0 : ∑ u ∈ range M, (if ratio 2 (base * M + u) = 0 then (1 : ℝ) else 0) =
      (cnt 2 k base 0 : ℝ) := by
    unfold cnt
    push_cast
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hc1 : ∑ u ∈ range M, (if ratio 2 (base * M + u) = 1 then (1 : ℝ) else 0) =
      (cnt 2 k base 1 : ℝ) := by
    unfold cnt
    push_cast
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [hc0, hc1]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hsum_nat := cnt_sum_eq_P 2 k base
  have hsum_real : (cnt 2 k base 0 : ℝ) + (cnt 2 k base 1 : ℝ) + (cnt 2 k base 2 : ℝ) = (M : ℝ) := by
    exact_mod_cast hsum_nat
  have hbd_int := cnt_three_mul_bound k base
  have hbd_real : |(3 : ℝ) * (cnt 2 k base 2 : ℝ) - (M : ℝ)| ≤ 2 := by
    have h := abs_le.mp hbd_int
    rw [abs_le]
    constructor
    · have h1 : (-2 : ℝ) ≤ ((3 * (cnt 2 k base 2 : ℤ) - (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast h.1
      push_cast at h1; linarith
    · have h2 : ((3 * (cnt 2 k base 2 : ℤ) - (M : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast h.2
      push_cast at h2; linarith
  have hrewrite :
      ((cnt 2 k base 0 : ℝ) + (cnt 2 k base 1 : ℝ) + (M : ℝ) * 2) - (4 / 9 : ℝ) * (6 * (M : ℝ)) =
        -((3 : ℝ) * (cnt 2 k base 2 : ℝ) - (M : ℝ)) / 3 := by
    linarith
  rw [hrewrite, abs_div, abs_neg]
  norm_num
  linarith

private lemma partialSum_split (f : ℕ → ℝ) (B Q R : ℕ) :
    partialSum f (Q * B + R) =
      (∑ base ∈ range Q, ∑ t ∈ range B, f (base * B + t)) +
      ∑ t ∈ range R, f (Q * B + t) := by
  unfold partialSum
  rw [Finset.sum_range_add]
  congr 1
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma characteristic_nonneg (n : ℕ) : 0 ≤ characteristic n := by
  unfold characteristic
  split_ifs <;> norm_num

private lemma characteristic_le_one (n : ℕ) : characteristic n ≤ 1 := by
  unfold characteristic
  split_ifs <;> norm_num

private theorem main_proof : Tendsto (average characteristic) atTop (nhds (4 / 9)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (9 * ε))
  have hk_lt_P : (k : ℝ) < (P 2 k : ℝ) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ P 2 k := two_pow_le_P 2 k
    exact_mod_cast lt_of_lt_of_le h1 h2
  set M := P 2 k
  set B := 6 * M
  have hM_pos_nat : 0 < M := P_pos 2 k
  have hB_pos_nat : 0 < B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat
  have hterm1 : (2 / 3 : ℝ) / (B : ℝ) < ε / 2 := by
    have hM_gt : 2 / (9 * ε) < (M : ℝ) := lt_trans hk hk_lt_P
    have h1 : 2 < (M : ℝ) * (9 * ε) := (div_lt_iff₀ (by positivity)).mp hM_gt
    rw [div_lt_iff₀ hB_pos]
    have hB_eq : (B : ℝ) = 6 * (M : ℝ) := by push_cast [B]; ring
    rw [hB_eq]
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (B : ℝ) / ε)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  have hterm2 : (B : ℝ) / (N : ℝ) < ε / 2 := by
    have hN_gt : 2 * (B : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hN_ge_N0)
    have h1 : 2 * (B : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    rw [div_lt_iff₀ hN_pos]
    linarith
  set Q := N / B
  set R := N % B
  have hN_eq : N = Q * B + R := by
    rw [mul_comm]
    exact (Nat.div_add_mod N B).symm
  have hR_lt : R < B := Nat.mod_lt N hB_pos_nat
  have hN_real : (N : ℝ) = (Q : ℝ) * (B : ℝ) + (R : ℝ) := by exact_mod_cast hN_eq
  rw [Real.dist_eq, average]
  have hdiff : partialSum characteristic N / (N : ℝ) - 4 / 9 =
      (partialSum characteristic N - (4 / 9 : ℝ) * (N : ℝ)) / (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    field_simp [hN_ne]
  rw [hdiff, abs_div, abs_of_pos hN_pos]
  have hsplit : partialSum characteristic N - (4 / 9 : ℝ) * (N : ℝ) =
      (∑ base ∈ range Q,
        ((∑ t ∈ range B, characteristic (base * B + t)) - (4 / 9 : ℝ) * (B : ℝ))) +
      ((∑ t ∈ range R, characteristic (Q * B + t)) - (4 / 9 : ℝ) * (R : ℝ)) := by
    conv_lhs => rw [hN_eq]
    rw [partialSum_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hpart1 :
      |∑ base ∈ range Q,
        ((∑ t ∈ range B, characteristic (base * B + t)) - (4 / 9 : ℝ) * (B : ℝ))| ≤
        (Q : ℝ) * (2 / 3 : ℝ) := by
    calc |∑ base ∈ range Q,
            ((∑ t ∈ range B, characteristic (base * B + t)) - (4 / 9 : ℝ) * (B : ℝ))|
        ≤ ∑ base ∈ range Q,
            |(∑ t ∈ range B, characteristic (base * B + t)) - (4 / 9 : ℝ) * (B : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _base ∈ range Q, (2 / 3 : ℝ) :=
          Finset.sum_le_sum fun base _ => block_sum_bound k base
      _ = (Q : ℝ) * (2 / 3 : ℝ) := by simp
  have hpart2 :
      |(∑ t ∈ range R, characteristic (Q * B + t)) - (4 / 9 : ℝ) * (R : ℝ)| ≤ (B : ℝ) := by
    have hrem_nn : 0 ≤ ∑ t ∈ range R, characteristic (Q * B + t) :=
      Finset.sum_nonneg fun t _ => characteristic_nonneg _
    have hrem_le : ∑ t ∈ range R, characteristic (Q * B + t) ≤ (R : ℝ) := by
      calc ∑ t ∈ range R, characteristic (Q * B + t)
          ≤ ∑ _t ∈ range R, (1 : ℝ) := Finset.sum_le_sum fun t _ => characteristic_le_one _
        _ = (R : ℝ) := by simp
    have hR_le_B : (R : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_lt hR_lt
    rw [abs_le]
    constructor <;> linarith
  have htot : |partialSum characteristic N - (4 / 9 : ℝ) * (N : ℝ)| ≤
      (Q : ℝ) * (2 / 3 : ℝ) + (B : ℝ) := by
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add hpart1 hpart2)
  have hQ_div : (Q : ℝ) * (2 / 3 : ℝ) / (N : ℝ) ≤ (2 / 3 : ℝ) / (B : ℝ) := by
    have hQB_le_N : (Q : ℝ) * (B : ℝ) ≤ (N : ℝ) := by
      rw [hN_real]
      have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      linarith
    rw [div_le_div_iff₀ hN_pos hB_pos]
    nlinarith
  calc |partialSum characteristic N - (4 / 9 : ℝ) * (N : ℝ)| / (N : ℝ)
      ≤ ((Q : ℝ) * (2 / 3 : ℝ) + (B : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right htot (le_of_lt hN_pos)
    _ = (Q : ℝ) * (2 / 3 : ℝ) / (N : ℝ) + (B : ℝ) / (N : ℝ) := add_div _ _ _
    _ ≤ (2 / 3 : ℝ) / (B : ℝ) + (B : ℝ) / (N : ℝ) := add_le_add hQ_div le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

end OMA.S_oeis_a369653_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a369653.main :=
  OMA.S_oeis_a369653_Proof.main_proof
