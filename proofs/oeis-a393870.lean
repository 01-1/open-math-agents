import OMAStatements.S_oeis_a393870
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEIS_A393870_Proof

open PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a393870

noncomputable section

/-! ### Part 1: 2-adic divisibility (`TwoDiv`) and dyadic rationals (`Dyadic`) -/

def TwoDiv (e : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd b ∧ q = ((2 : ℚ) ^ e * (a : ℚ)) / (b : ℚ)

lemma TwoDiv.zero (e : ℕ) : TwoDiv e 0 :=
  ⟨0, 1, odd_one, by simp⟩

lemma TwoDiv.one_zero : TwoDiv 0 1 :=
  ⟨1, 1, odd_one, by simp⟩

lemma TwoDiv.natCast (n : ℕ) : TwoDiv 0 (n : ℚ) :=
  ⟨n, 1, odd_one, by simp⟩

lemma TwoDiv.mono {e₁ e₂ : ℕ} {q : ℚ} (h : e₁ ≤ e₂) (hq : TwoDiv e₂ q) : TwoDiv e₁ q := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨(2 : ℤ) ^ (e₂ - e₁) * a, b, hb, ?_⟩
  have hpow : (2 : ℚ) ^ e₁ * (2 : ℚ) ^ (e₂ - e₁) = (2 : ℚ) ^ e₂ := by
    rw [← pow_add, Nat.add_sub_of_le h]
  push_cast
  rw [← mul_assoc, hpow]

lemma TwoDiv.add {e : ℕ} {p q : ℚ} (hp : TwoDiv e p) (hq : TwoDiv e q) : TwoDiv e (p + q) := by
  rcases hp with ⟨a₁, b₁, hb₁, rfl⟩
  rcases hq with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hb₁).ne'
  have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hb₂).ne'
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  push_cast
  field_simp

lemma TwoDiv.neg {e : ℕ} {q : ℚ} (hq : TwoDiv e q) : TwoDiv e (-q) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma TwoDiv.sub {e : ℕ} {p q : ℚ} (hp : TwoDiv e p) (hq : TwoDiv e q) : TwoDiv e (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma TwoDiv.mul {e₁ e₂ : ℕ} {p q : ℚ} (hp : TwoDiv e₁ p) (hq : TwoDiv e₂ q) :
    TwoDiv (e₁ + e₂) (p * q) := by
  rcases hp with ⟨a₁, b₁, hb₁, rfl⟩
  rcases hq with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma TwoDiv.mul_nat {e : ℕ} {q : ℚ} (m : ℕ) (hq : TwoDiv e q) : TwoDiv e ((m : ℚ) * q) := by
  simpa using (TwoDiv.natCast m).mul hq

lemma TwoDiv.mul_two_pow {e k : ℕ} {q : ℚ} (hq : TwoDiv e q) :
    TwoDiv (k + e) ((2 : ℚ) ^ k * q) := by
  have hk : TwoDiv k ((2 : ℚ) ^ k) := ⟨1, 1, odd_one, by simp⟩
  simpa using hk.mul hq

lemma TwoDiv.div_two_pow {e k : ℕ} {q : ℚ} (hq : TwoDiv (e + k) q) :
    TwoDiv e (q / (2 : ℚ) ^ k) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨a, b, hb, ?_⟩
  rw [pow_add]
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp

lemma TwoDiv.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (e : ℕ)
    (hf : ∀ i ∈ s, TwoDiv e (f i)) : TwoDiv e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TwoDiv.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma TwoDiv.of_factorial_dvd {e a b : ℕ} {q : ℚ} (hab : a ≤ b)
    (hq : TwoDiv e ((a.factorial : ℚ) * q)) : TwoDiv e ((b.factorial : ℚ) * q) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hab
  have hk' : (b.factorial : ℚ) * q = (k : ℚ) * ((a.factorial : ℚ) * q) := by
    rw [hk]; push_cast; ring
  rw [hk']
  exact hq.mul_nat k

lemma TwoDiv.mul_factorial {e₁ e₂ a b c : ℕ} {p q : ℚ} (habc : a + b ≤ c)
    (hp : TwoDiv e₁ ((a.factorial : ℚ) * p)) (hq : TwoDiv e₂ ((b.factorial : ℚ) * q)) :
    TwoDiv (e₁ + e₂) ((c.factorial : ℚ) * (p * q)) := by
  have h1 : a.factorial * b.factorial ∣ c.factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add a b).trans (Nat.factorial_dvd_factorial habc)
  obtain ⟨k, hk⟩ := h1
  have hmul := hp.mul hq
  have heq : (c.factorial : ℚ) * (p * q) =
      (k : ℚ) * (((a.factorial : ℚ) * p) * ((b.factorial : ℚ) * q)) := by
    rw [hk]; push_cast; ring
  rw [heq]
  exact hmul.mul_nat k

lemma factorial_two_part (m : ℕ) :
    ∃ v u : ℕ, Odd u ∧ v ≤ m ∧ m.factorial = 2 ^ v * u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m
    · exact ⟨0, 1, odd_one, le_rfl, by simp⟩
    · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | hodd
      · have hm : m + 1 = 2 * k := by omega
        have hk_pos : 0 < k := by omega
        have hk_lt : k < m + 1 := by omega
        obtain ⟨v, u, hu, hvk, hfk⟩ := ih k hk_lt
        -- Show (2*k)! = 2^k * k! * odd
        have hdouble : ∀ j : ℕ, ∃ w : ℕ, Odd w ∧ (2 * j).factorial = 2 ^ j * j.factorial * w := by
          intro j
          induction j with
          | zero => exact ⟨1, odd_one, by simp⟩
          | succ j ihj =>
            obtain ⟨w, hw, hfj⟩ := ihj
            refine ⟨(2 * j + 1) * w, (odd_two_mul_add_one j).mul hw, ?_⟩
            have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
            rw [h1, Nat.factorial_succ, Nat.factorial_succ, hfj, Nat.factorial_succ]
            ring
        obtain ⟨w, hw, hdw⟩ := hdouble k
        refine ⟨k + v, u * w, hu.mul hw, by omega, ?_⟩
        rw [hm, hdw, hfk, pow_add]
        ring
      · obtain ⟨v, u, hu, hvm, hfm⟩ := ih m (Nat.lt_succ_self m)
        refine ⟨v, (m + 1) * u, hodd.mul hu, by omega, ?_⟩
        rw [Nat.factorial_succ, hfm]
        ring

lemma TwoDiv.of_mul_factorial {e m : ℕ} {q : ℚ} (hm : m ≤ e)
    (hq : TwoDiv e ((m.factorial : ℚ) * q)) : TwoDiv (e - m) q := by
  obtain ⟨v, u, hu, hvm, hfm⟩ := factorial_two_part m
  rcases hq with ⟨a, b, hb, hqeq⟩
  have hu' : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hu).ne'
  have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
  have hfm' : (m.factorial : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hfm
  refine ⟨(2 : ℤ) ^ (m - v) * a, b * u, hb.mul hu, ?_⟩
  have hq' : q = (2 : ℚ) ^ e * (a : ℚ) / ((b : ℚ) * ((2 : ℚ) ^ v * (u : ℚ))) := by
    have h1 : ((2 : ℚ) ^ v * (u : ℚ)) * q = (2 : ℚ) ^ e * (a : ℚ) / (b : ℚ) := by
      rwa [← hfm']
    have hprod : (2 : ℚ) ^ v * (u : ℚ) ≠ 0 := mul_ne_zero h2v hu'
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hb).ne'
    apply mul_left_cancel₀ hprod
    rw [h1]
    field_simp
  rw [hq']
  have hpow : (2 : ℚ) ^ (e - m) * (2 : ℚ) ^ (m - v) * (2 : ℚ) ^ v = (2 : ℚ) ^ e := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  push_cast
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hb).ne'
  field_simp
  rw [← hpow]
  ring

def Dyadic (q : ℚ) : Prop :=
  ∃ (a : ℤ) (e : ℕ), q = (a : ℚ) / (2 : ℚ) ^ e

lemma Dyadic.zero : Dyadic 0 := ⟨0, 0, by simp⟩
lemma Dyadic.one : Dyadic 1 := ⟨1, 0, by simp⟩
lemma Dyadic.natCast (n : ℕ) : Dyadic (n : ℚ) := ⟨n, 0, by simp⟩

lemma Dyadic.add {p q : ℚ} (hp : Dyadic p) (hq : Dyadic q) : Dyadic (p + q) := by
  rcases hp with ⟨a₁, e₁, rfl⟩
  rcases hq with ⟨a₂, e₂, rfl⟩
  refine ⟨a₁ * 2 ^ e₂ + a₂ * 2 ^ e₁, e₁ + e₂, ?_⟩
  push_cast
  rw [pow_add]
  have h1 : (2 : ℚ) ^ e₁ ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ e₂ ≠ 0 := by positivity
  field_simp

lemma Dyadic.neg {q : ℚ} (hq : Dyadic q) : Dyadic (-q) := by
  rcases hq with ⟨a, e, rfl⟩
  exact ⟨-a, e, by push_cast; ring⟩

lemma Dyadic.sub {p q : ℚ} (hp : Dyadic p) (hq : Dyadic q) : Dyadic (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma Dyadic.mul {p q : ℚ} (hp : Dyadic p) (hq : Dyadic q) : Dyadic (p * q) := by
  rcases hp with ⟨a₁, e₁, rfl⟩
  rcases hq with ⟨a₂, e₂, rfl⟩
  exact ⟨a₁ * a₂, e₁ + e₂, by push_cast; rw [pow_add]; ring⟩

lemma Dyadic.div_two_pow {q : ℚ} (hq : Dyadic q) (k : ℕ) : Dyadic (q / (2 : ℚ) ^ k) := by
  rcases hq with ⟨a, e, rfl⟩
  exact ⟨a, e + k, by rw [pow_add, div_div]⟩

lemma Dyadic.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, Dyadic (f i)) :
    Dyadic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dyadic.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma odd_int_of_dyadic_twoDiv {q : ℚ} (hd : Dyadic q) (ht : TwoDiv 1 (q - 1)) :
    ∃ z : ℤ, Odd z ∧ q = (z : ℚ) := by
  rcases hd with ⟨a, e, rfl⟩
  rcases ht with ⟨c, b, hb, hteq⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hb).ne'
  have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
  have hq_eq : (a : ℚ) * (b : ℚ) = ((2 * c + (b : ℤ)) : ℚ) * (2 : ℚ) ^ e := by
    have h1 : (a : ℚ) / (2 : ℚ) ^ e - 1 = (2 * (c : ℚ)) / (b : ℚ) := by
      simpa [pow_one] using hteq
    field_simp at h1
    push_cast
    linarith
  have hint : a * (b : ℤ) = (2 * c + (b : ℤ)) * (2 : ℤ) ^ e := by
    exact_mod_cast hq_eq
  have hcop : IsCoprime ((2 : ℤ) ^ e) (b : ℤ) := by
    apply IsCoprime.pow_left
    rcases hb with ⟨k, rfl⟩
    refine ⟨-(k : ℤ), 1, ?_⟩
    push_cast; ring
  have hdvd : (2 : ℤ) ^ e ∣ a := by
    have : (2 : ℤ) ^ e ∣ a * (b : ℤ) := ⟨2 * c + b, by rw [hint, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨z, rfl⟩ := hdvd
  have hzb : z * (b : ℤ) = 2 * c + (b : ℤ) := by
    have h2ez : (2 : ℤ) ^ e ≠ 0 := by positivity
    apply mul_left_cancel₀ h2ez
    linarith
  have hodd_z : Odd z := by
    by_contra hnot
    rw [Int.not_odd_iff_even] at hnot
    rcases hnot with ⟨t, rfl⟩
    rcases hb with ⟨k, rfl⟩
    push_cast at hzb
    have hdiv : (2 : ℤ) ∣ (2 * (k : ℤ) + 1) := ⟨t * (2 * (k : ℤ) + 1) - c, by linarith⟩
    rcases hdiv with ⟨r, hr⟩
    omega
  refine ⟨z, hodd_z, ?_⟩
  push_cast
  field_simp

/-! ### Part 2: Power series `subst`, `iterate`, truncation, and perturbation -/

section PowerSeriesBasic

variable {R : Type*} [CommRing R]

lemma hasSubst_of_cc0 {a : R⟦X⟧} (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero' ha

lemma coeff_X_mul (f : R⟦X⟧) (k : ℕ) : coeff (k + 1) (X * f) = coeff k f := by
  rw [← pow_one X, coeff_X_pow_mul']
  simp

lemma coeff_X_mul_zero (f : R⟦X⟧) : coeff 0 (X * f) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]

lemma coeff_pow_eq_zero_of_lt {a : R⟦X⟧} (ha : constantCoeff a = 0) {d e : ℕ} (h : e < d) :
    coeff e (a ^ d) = 0 := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr ha
  rw [mul_pow, coeff_X_pow_mul']
  simp [Nat.not_le_of_lt h]

lemma coeff_subst_eq_sum {a : R⟦X⟧} (ha : constantCoeff a = 0) (f : R⟦X⟧) (e : ℕ) :
    coeff e (subst a f) = ∑ d ∈ Finset.range (e + 1), coeff d f * coeff e (a ^ d) := by
  rw [coeff_subst' (hasSubst_of_cc0 ha) f e, finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    push Not at hle
    have hlt : e < d := Nat.lt_of_succ_le hle
    exact hd (by rw [coeff_pow_eq_zero_of_lt ha hlt, mul_zero])

lemma constantCoeff_subst_zero {a f : R⟦X⟧} (ha : constantCoeff a = 0) (hf : constantCoeff f = 0) :
    constantCoeff (subst a f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst_eq_sum ha]
  simp [hf]

lemma coeff_one_subst {a f : R⟦X⟧} (ha : constantCoeff a = 0) :
    coeff 1 (subst a f) = coeff 1 f * coeff 1 a := by
  rw [coeff_subst_eq_sum ha]
  simp [Finset.sum_range_succ]

lemma tangent_subst {a f : R⟦X⟧} (ha : Tangent a) (hf : Tangent f) :
    Tangent (PowerSeries.subst a f) :=
  ⟨constantCoeff_subst_zero ha.1 hf.1, by rw [coeff_one_subst ha.1, hf.2, ha.2, mul_one]⟩

lemma tangent_X : Tangent (X : R⟦X⟧) :=
  ⟨by simp, by simp⟩

lemma tangent_iterate {f : R⟦X⟧} (hf : Tangent f) (k : ℕ) :
    Tangent (OMA.S_oeis_a393870.iterate f k) := by
  induction k with
  | zero => exact tangent_X
  | succ k ih => exact tangent_subst hf ih

lemma coeff_pow_self_of_tangent {a : R⟦X⟧} (ha : Tangent a) (d : ℕ) :
    coeff d (a ^ d) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, coeff_mul, Finset.sum_eq_single (d, 1)]
    · rw [ih, ha.2, mul_one]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hne' : i ≠ d ∨ j ≠ 1 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      by_cases hi : i < d
      · rw [coeff_pow_eq_zero_of_lt ha.1 hi, zero_mul]
      · have hj : j = 0 := by omega
        subst hj
        rw [coeff_zero_eq_constantCoeff, ha.1, mul_zero]
    · simp

lemma coeff_pow_succ_of_tangent {a : R⟦X⟧} (ha : Tangent a) (d : ℕ) :
    coeff (d + 1) (a ^ d) = (d : R) * coeff 2 a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    have hsub : ∀ p ∈ Finset.antidiagonal (d + 2), p ≠ (d, 2) ∧ p ≠ (d + 1, 1) →
        coeff p.1 (a ^ d) * coeff p.2 a = 0 := by
      rintro ⟨i, j⟩ hij ⟨h1, h2⟩
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : i < d
      · rw [coeff_pow_eq_zero_of_lt ha.1 hi, zero_mul]
      · have hj : j = 0 := by
          by_contra hj0
          have : i = d ∨ i = d + 1 := by omega
          rcases this with rfl | rfl
          · exact h1 (by ext <;> omega)
          · exact h2 (by ext <;> omega)
        subst hj
        rw [coeff_zero_eq_constantCoeff, ha.1, mul_zero]
    have hmem1 : (d, 2) ∈ Finset.antidiagonal (d + 2) := by simp
    have hmem2 : (d + 1, 1) ∈ Finset.antidiagonal (d + 2) := by simp
    have hne : (d, 2) ≠ (d + 1, 1) := by simp
    rw [Finset.sum_eq_add (d, 2) (d + 1, 1) hne hsub
      (fun h => absurd hmem1 h) (fun h => absurd hmem2 h)]
    rw [coeff_pow_self_of_tangent ha, ih, ha.2]
    push_cast
    ring

lemma coeff_mul_congr {a a' b b' : R⟦X⟧} {N : ℕ}
    (ha : ∀ i ≤ N, coeff i a = coeff i a') (hb : ∀ i ≤ N, coeff i b = coeff i b') :
    ∀ i ≤ N, coeff i (a * b) = coeff i (a' * b') := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [ha p.1 (by omega), hb p.2 (by omega)]

lemma coeff_pow_congr {a a' : R⟦X⟧} {N : ℕ}
    (ha : ∀ i ≤ N, coeff i a = coeff i a') (d : ℕ) :
    ∀ i ≤ N, coeff i (a ^ d) = coeff i (a' ^ d) := by
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hi
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih ha i hi

lemma coeff_subst_congr {a a' f f' : R⟦X⟧} {N : ℕ}
    (ha0 : constantCoeff a = 0) (ha0' : constantCoeff a' = 0)
    (ha : ∀ i ≤ N, coeff i a = coeff i a') (hf : ∀ i ≤ N, coeff i f = coeff i f') :
    ∀ i ≤ N, coeff i (subst a f) = coeff i (subst a' f') := by
  intro i hi
  rw [coeff_subst_eq_sum ha0, coeff_subst_eq_sum ha0']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [hf d (by omega), coeff_pow_congr ha d i hi]

lemma coeff_iterate_congr {f f' : R⟦X⟧} {N : ℕ}
    (hf0 : constantCoeff f = 0) (hf0' : constantCoeff f' = 0)
    (hf : ∀ i ≤ N, coeff i f = coeff i f') (k : ℕ) :
    ∀ i ≤ N, coeff i (OMA.S_oeis_a393870.iterate f k) = coeff i (OMA.S_oeis_a393870.iterate f' k) := by
  induction k with
  | zero => intro i _; rfl
  | succ k ih => exact coeff_subst_congr hf0 hf0' hf ih

lemma coeff_pow_perturb {a a' : R⟦X⟧} {m : ℕ} (hm : 2 ≤ m)
    (ha : Tangent a) (ha' : Tangent a')
    (hlt : ∀ i < m, coeff i a' = coeff i a) (d : ℕ) (hd : 2 ≤ d) :
    coeff m (a' ^ d) = coeff m (a ^ d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_lt_of_le (show p.2 ≤ m by omega) with hp2 | hp2
    · have hp1 : p.1 = 0 := by omega
      rw [hp1, coeff_pow_eq_zero_of_lt ha'.1 (by omega : 0 < d),
        coeff_pow_eq_zero_of_lt ha.1 (by omega : 0 < d), zero_mul, zero_mul]
    · rcases eq_or_lt_of_le (show p.1 ≤ m by omega) with hp1 | hp1
      · have hp20 : p.2 = 0 := by omega
        rw [hp20, coeff_zero_eq_constantCoeff, ha'.1, ha.1,
          mul_zero, mul_zero]
      · rw [hlt p.2 hp2]
        have hcongr : coeff p.1 (a' ^ d) = coeff p.1 (a ^ d) :=
          coeff_pow_congr (N := m - 1) (fun i hi => hlt i (by omega)) d p.1 (by omega)
        rw [hcongr]

lemma coeff_subst_perturb {a a' f f' : R⟦X⟧} {m : ℕ} {c₁ c₂ : R} (hm : 2 ≤ m)
    (ha : Tangent a) (ha' : Tangent a') (hf : Tangent f) (hf' : Tangent f')
    (ha_lt : ∀ i < m, coeff i a' = coeff i a) (ha_eq : coeff m a' = coeff m a + c₁)
    (hf_lt : ∀ i < m, coeff i f' = coeff i f) (hf_eq : coeff m f' = coeff m f + c₂) :
    (∀ i < m, coeff i (subst a' f') = coeff i (subst a f)) ∧
    coeff m (subst a' f') = coeff m (subst a f) + c₁ + c₂ := by
  constructor
  · intro i hi
    exact coeff_subst_congr ha'.1 ha.1
      (fun j hj => ha_lt j (by omega)) (fun j hj => hf_lt j (by omega)) i le_rfl
  · rw [coeff_subst_eq_sum ha'.1, coeff_subst_eq_sum ha.1]
    have hsplit : ∀ (g : ℕ → R),
        ∑ d ∈ Finset.range (m + 1), g d =
        g 0 + g 1 + (∑ d ∈ Finset.Ico 2 m, g d) + g m := by
      intro g
      rw [Finset.sum_range_succ]
      have h1 : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    rw [hsplit, hsplit]
    have h0' : coeff 0 f' = 0 := by rw [coeff_zero_eq_constantCoeff, hf'.1]
    have h0 : coeff 0 f = 0 := by rw [coeff_zero_eq_constantCoeff, hf.1]
    have hIco : ∑ d ∈ Finset.Ico 2 m, coeff d f' * coeff m (a' ^ d) =
        ∑ d ∈ Finset.Ico 2 m, coeff d f * coeff m (a ^ d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      rw [hf_lt d hd.2, coeff_pow_perturb hm ha ha' ha_lt d hd.1]
    rw [h0', h0, zero_mul, zero_mul, hf'.2, hf.2, one_mul, one_mul, pow_one, pow_one,
      ha_eq, hIco, hf_eq, coeff_pow_self_of_tangent ha', coeff_pow_self_of_tangent ha]
    ring

lemma coeff_iterate_perturb {f f' : R⟦X⟧} {m : ℕ} {c : R} (hm : 2 ≤ m)
    (hf : Tangent f) (hf' : Tangent f')
    (hlt : ∀ i < m, coeff i f' = coeff i f) (heq : coeff m f' = coeff m f + c) (k : ℕ) :
    (∀ i < m, coeff i (OMA.S_oeis_a393870.iterate f' k) = coeff i (OMA.S_oeis_a393870.iterate f k)) ∧
    coeff m (OMA.S_oeis_a393870.iterate f' k) = coeff m (OMA.S_oeis_a393870.iterate f k) + (k : R) * c := by
  induction k with
  | zero => simp [OMA.S_oeis_a393870.iterate]
  | succ k ih =>
    obtain ⟨hlt_k, heq_k⟩ := ih
    have h := coeff_subst_perturb hm hf hf' (tangent_iterate hf k) (tangent_iterate hf' k)
      hlt heq hlt_k heq_k
    refine ⟨h.1, ?_⟩
    rw [OMA.S_oeis_a393870.iterate, OMA.S_oeis_a393870.iterate, h.2]
    push_cast
    ring

end PowerSeriesBasic

/-! ### Part 3: Uniqueness and direct recursive (dyadic) construction of `f₀` -/

lemma defines_unique {f g : ℚ⟦X⟧} (hf : Defines f) (hg : Defines g) : f = g := by
  ext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | n
    · rw [coeff_zero_eq_constantCoeff, hf.1.1, hg.1.1]
    · rw [hf.1.2, hg.1.2]
    · rw [hf.2.1, hg.2.1]
    · have hm : 2 ≤ n + 3 := by omega
      have hlt : ∀ i < n + 3, coeff i f = coeff i g := fun i hi => ih i hi
      have hpert := coeff_iterate_perturb (c := coeff (n + 3) f - coeff (n + 3) g)
        hm hg.1 hf.1 hlt (by ring) (2 ^ (n + 1))
      have hdef_f := hf.2.2 (n + 1) (Nat.succ_pos n)
      have hdef_g := hg.2.2 (n + 1) (Nat.succ_pos n)
      have hprev : coeff (n + 2) (OMA.S_oeis_a393870.iterate f (2 ^ (n + 1))) =
          coeff (n + 2) (OMA.S_oeis_a393870.iterate g (2 ^ (n + 1))) :=
        hpert.1 (n + 2) (by omega)
      have hsame : coeff (n + 3) (OMA.S_oeis_a393870.iterate f (2 ^ (n + 1))) =
          coeff (n + 3) (OMA.S_oeis_a393870.iterate g (2 ^ (n + 1))) := by
        rw [hdef_f, hdef_g, hprev]
      have hdiff : ((2 ^ (n + 1) : ℕ) : ℚ) * (coeff (n + 3) f - coeff (n + 3) g) = 0 := by
        linarith [hpert.2]
      have hne : ((2 ^ (n + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have h0 : coeff (n + 3) f - coeff (n + 3) g = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left hne
      linarith

def fSeq : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    let f_tr : ℚ⟦X⟧ := mk (fun i => if _ : i < n + 3 then fSeq i else 0)
    let g := OMA.S_oeis_a393870.iterate f_tr (2 ^ (n + 1))
    (((n + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (n + 1) * coeff (n + 2) g - coeff (n + 3) g) /
      (2 : ℚ) ^ (n + 1)
termination_by k => k

def f₀ : ℚ⟦X⟧ := mk fSeq

lemma tangent_f₀ : Tangent f₀ := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]; simp [f₀, fSeq]
  · simp [f₀, fSeq]

lemma defines_f₀ : Defines f₀ := by
  refine ⟨tangent_f₀, by simp [f₀, fSeq], ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f_tr : ℚ⟦X⟧ := mk (fun i => if i < m + 3 then fSeq i else 0)
  have hf_tr_tan : Tangent f_tr := by
    refine ⟨?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff]; simp [f_tr, fSeq]
    · simp [f_tr, fSeq]
  have hlt : ∀ i < m + 3, coeff i f₀ = coeff i f_tr := by
    intro i hi
    simp [f₀, f_tr, hi]
  have heq : coeff (m + 3) f₀ = coeff (m + 3) f_tr + fSeq (m + 3) := by
    simp [f₀, f_tr]
  have hpert := coeff_iterate_perturb (by omega : 2 ≤ m + 3) hf_tr_tan tangent_f₀
    hlt heq (2 ^ (m + 1))
  have hval : fSeq (m + 3) =
      (((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (m + 1) *
        coeff (m + 2) (OMA.S_oeis_a393870.iterate f_tr (2 ^ (m + 1))) -
        coeff (m + 3) (OMA.S_oeis_a393870.iterate f_tr (2 ^ (m + 1)))) /
      (2 : ℚ) ^ (m + 1) := by
    rw [fSeq]; rfl
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  rw [hpert.1 (m + 2) (by omega), hpert.2, hval]
  push_cast
  field_simp
  ring

lemma dyadic_coeff_mul {a b : ℚ⟦X⟧} (ha : ∀ i, Dyadic (coeff i a)) (hb : ∀ i, Dyadic (coeff i b)) :
    ∀ i, Dyadic (coeff i (a * b)) := by
  intro i
  rw [coeff_mul]
  exact Dyadic.sum _ _ fun p _ => (ha p.1).mul (hb p.2)

lemma dyadic_coeff_pow {a : ℚ⟦X⟧} (ha : ∀ i, Dyadic (coeff i a)) (d : ℕ) :
    ∀ i, Dyadic (coeff i (a ^ d)) := by
  induction d with
  | zero =>
    intro i
    by_cases hi : i = 0
    · subst hi; simp [Dyadic.one]
    · simp [hi, Dyadic.zero]
  | succ d ih =>
    rw [pow_succ]
    exact dyadic_coeff_mul ih ha

lemma dyadic_coeff_subst {a f : ℚ⟦X⟧} (ha0 : constantCoeff a = 0)
    (ha : ∀ i, Dyadic (coeff i a)) (hf : ∀ i, Dyadic (coeff i f)) :
    ∀ i, Dyadic (coeff i (subst a f)) := by
  intro i
  rw [coeff_subst_eq_sum ha0]
  exact Dyadic.sum _ _ fun d _ => (hf d).mul (dyadic_coeff_pow ha d i)

lemma dyadic_coeff_iterate {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : ∀ i, Dyadic (coeff i f)) (k : ℕ) :
    ∀ i, Dyadic (coeff i (OMA.S_oeis_a393870.iterate f k)) := by
  induction k with
  | zero =>
    intro i
    by_cases hi : i = 1
    · subst hi; simp [OMA.S_oeis_a393870.iterate, Dyadic.one]
    · simp [OMA.S_oeis_a393870.iterate, coeff_X, hi, Dyadic.zero]
  | succ k ih =>
    exact dyadic_coeff_subst hf0 hf ih

lemma dyadic_fSeq (k : ℕ) : Dyadic (fSeq k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | n
    · simp [fSeq, Dyadic.zero]
    · simp [fSeq, Dyadic.one]
    · simp [fSeq, Dyadic.one]
    · rw [fSeq]
      set f_tr : ℚ⟦X⟧ := mk (fun i => if i < n + 3 then fSeq i else 0)
      have hf_tr0 : constantCoeff f_tr = 0 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [f_tr, fSeq]
      have hf_tr_d : ∀ i, Dyadic (coeff i f_tr) := by
        intro i
        simp only [f_tr, coeff_mk]
        split_ifs with h
        · exact ih i h
        · exact Dyadic.zero
      have hg_d := dyadic_coeff_iterate hf_tr0 hf_tr_d (2 ^ (n + 1))
      apply Dyadic.div_two_pow
      apply Dyadic.sub
      · simpa using ((Dyadic.natCast (n + 1)).mul (Dyadic.natCast (2 ^ (n + 1)))).mul (hg_d (n + 2))
      · exact hg_d (n + 3)

/-! ### Part 4: The family `φ t`, conjugation `conj Φ t`, and perturbation -/

def phi (t : ℚ) : ℚ⟦X⟧ := mk (fun k => if k = 0 then 0 else t ^ (k - 1))

lemma tangent_phi (t : ℚ) : Tangent (phi t) := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]; simp [phi]
  · simp [phi]

lemma one_sub_C_mul_X_mul_phi (t : ℚ) : (1 - C t * X) * phi t = X := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  rcases k with _ | k
  · simp [phi]
  · rw [coeff_X_mul]
    rcases k with _ | k
    · simp [phi]
    · simp [phi, pow_succ', coeff_X]

lemma phi_zero : phi 0 = X := by
  ext k
  rcases k with _ | _ | k <;> simp [phi, coeff_X]

lemma cancel_one_sub_cc0 {u a b : ℚ⟦X⟧} (hu : constantCoeff u = 0)
    (h : (1 - u) * a = (1 - u) * b) : a = b := by
  have hsub : (1 - u) * (a - b) = 0 := by rw [mul_sub, h, sub_self]
  suffices h0 : a - b = 0 from sub_eq_zero.mp h0
  ext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hk := congrArg (coeff k) hsub
    rw [sub_mul, one_mul, map_sub, map_zero, sub_eq_zero] at hk
    rw [hk, coeff_mul, map_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, hu, zero_mul]
    · rw [ih p.2 (by omega), map_zero, mul_zero]

lemma subst_phi_phi (s t : ℚ) : subst (phi t) (phi s) = phi (s + t) := by
  have ht : HasSubst (phi t) := hasSubst_of_cc0 (tangent_phi t).1
  have h1 : subst (phi t) ((1 - C s * X) * phi s) = subst (phi t) X :=
    congrArg (subst (phi t)) (one_sub_C_mul_X_mul_phi s)
  rw [subst_mul ht, subst_sub ht, subst_mul ht, subst_X ht] at h1
  have hC1 : subst (phi t) (1 : ℚ⟦X⟧) = 1 := by
    rw [← map_one C, subst_C]; rfl
  have hCs : subst (phi t) (C s) = C s := by rw [subst_C]; rfl
  rw [hC1, hCs] at h1
  have h2 : (1 - C t * X) * ((1 - C s * phi t) * subst (phi t) (phi s)) =
      (1 - C t * X) * phi t := congrArg ((1 - C t * X) * ·) h1
  rw [one_sub_C_mul_X_mul_phi t] at h2
  have h4 : (1 - C t * X) * (1 - C s * phi t) = 1 - C (s + t) * X := by
    have hmul : (1 - C t * X) * (C s * phi t) = C s * X := by
      rw [mul_left_comm, one_sub_C_mul_X_mul_phi t]
    rw [mul_sub, mul_one, hmul, map_add]
    ring
  rw [← mul_assoc, h4] at h2
  have h3 : (1 - C (s + t) * X) * subst (phi t) (phi s) =
      (1 - C (s + t) * X) * phi (s + t) := by
    rw [h2, one_sub_C_mul_X_mul_phi (s + t)]
  exact cancel_one_sub_cc0 (by simp) h3

def substInvTan (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) : ℚ⟦X⟧ :=
  Φ.substInvOfIsUnit (by rw [hΦ.2]; exact isUnit_one)

lemma tangent_substInvTan (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) : Tangent (substInvTan Φ hΦ) := by
  refine ⟨?_, ?_⟩
  · exact PowerSeries.constantCoeff_substInvOfIsUnit Φ (by rw [hΦ.2]; exact isUnit_one)
  · simp [substInvTan, PowerSeries.coeff_one_substInvOfIsUnit, hΦ.2]

lemma subst_substInvTan_right (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) :
    subst (substInvTan Φ hΦ) Φ = X :=
  PowerSeries.subst_substInvOfIsUnit_right Φ hΦ.1 (by rw [hΦ.2]; exact isUnit_one)

lemma subst_substInvTan_left (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) :
    subst Φ (substInvTan Φ hΦ) = X :=
  PowerSeries.subst_substInvOfIsUnit_left Φ hΦ.1 (by rw [hΦ.2]; exact isUnit_one)

def conj (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (t : ℚ) : ℚ⟦X⟧ :=
  subst (subst Φ (phi t)) (substInvTan Φ hΦ)

lemma tangent_conj (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (t : ℚ) : Tangent (conj Φ hΦ t) :=
  tangent_subst (tangent_subst hΦ (tangent_phi t)) (tangent_substInvTan Φ hΦ)

lemma subst_conj_self (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (t : ℚ) :
    subst (conj Φ hΦ t) Φ = subst Φ (phi t) := by
  unfold conj
  have h1 : HasSubst (subst Φ (phi t)) := hasSubst_of_cc0 (tangent_subst hΦ (tangent_phi t)).1
  have h2 : HasSubst (substInvTan Φ hΦ) := hasSubst_of_cc0 (tangent_substInvTan Φ hΦ).1
  rw [← subst_comp_subst_apply h2 h1, subst_substInvTan_right Φ hΦ, subst_X h1]

lemma conj_eq (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (t : ℚ) :
    (1 - C t * Φ) * subst (conj Φ hΦ t) Φ = Φ := by
  rw [subst_conj_self]
  have hΦs : HasSubst Φ := hasSubst_of_cc0 hΦ.1
  have h := congrArg (subst Φ) (one_sub_C_mul_X_mul_phi t)
  rw [subst_mul hΦs, subst_sub hΦs, subst_mul hΦs, subst_X hΦs] at h
  have hC1 : subst Φ (1 : ℚ⟦X⟧) = 1 := by rw [← map_one C, subst_C]; rfl
  have hCt : subst Φ (C t) = C t := by rw [subst_C]; rfl
  rwa [hC1, hCt] at h

lemma iterate_conj_one (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (m : ℕ) :
    OMA.S_oeis_a393870.iterate (conj Φ hΦ 1) m = conj Φ hΦ (m : ℚ) := by
  induction m with
  | zero =>
    simp [OMA.S_oeis_a393870.iterate, conj, phi_zero, subst_X (hasSubst_of_cc0 hΦ.1),
      subst_substInvTan_left]
  | succ m ih =>
    rw [OMA.S_oeis_a393870.iterate, ih]
    unfold conj
    have hΦs : HasSubst Φ := hasSubst_of_cc0 hΦ.1
    have hinv : HasSubst (substInvTan Φ hΦ) := hasSubst_of_cc0 (tangent_substInvTan Φ hΦ).1
    have h1 : HasSubst (subst Φ (phi 1)) := hasSubst_of_cc0 (tangent_subst hΦ (tangent_phi 1)).1
    have hm : HasSubst (subst Φ (phi (m : ℚ))) :=
      hasSubst_of_cc0 (tangent_subst hΦ (tangent_phi (m : ℚ))).1
    have hc1 : HasSubst (subst (subst Φ (phi 1)) (substInvTan Φ hΦ)) :=
      hasSubst_of_cc0 (tangent_conj Φ hΦ 1).1
    rw [subst_comp_subst_apply hm hc1, subst_comp_subst_apply hΦs hc1]
    have hmid : subst (subst (subst Φ (phi 1)) (substInvTan Φ hΦ)) Φ = subst Φ (phi 1) :=
      subst_conj_self Φ hΦ 1
    rw [hmid, ← subst_comp_subst_apply (hasSubst_of_cc0 (tangent_phi 1).1) hΦs,
      subst_phi_phi (m : ℚ) 1]
    push_cast
    rw [add_comm]

lemma coeff_two_conj (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (t : ℚ) :
    coeff 2 (conj Φ hΦ t) = t := by
  have heq := congrArg (coeff 2) (conj_eq Φ hΦ t)
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at heq
  have hg := tangent_conj Φ hΦ t
  have h1 : coeff 2 (subst (conj Φ hΦ t) Φ) = coeff 2 (conj Φ hΦ t) + coeff 2 Φ := by
    rw [coeff_subst_eq_sum hg.1]
    simp [Finset.sum_range_succ, hΦ.1, hΦ.2, coeff_pow_self_of_tangent hg]
  have h2 : coeff 2 (Φ * subst (conj Φ hΦ t) Φ) = 1 := by
    have htan := tangent_subst hg hΦ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hΦ.1, hΦ.2, htan.1, htan.2]
  rw [h1, h2] at heq
  linarith

lemma coeff_three_conj_of_c2_zero (Φ : ℚ⟦X⟧) (hΦ : Tangent Φ) (h2 : coeff 2 Φ = 0) (t : ℚ) :
    coeff 3 (conj Φ hΦ t) = t ^ 2 := by
  have heq := congrArg (coeff 3) (conj_eq Φ hΦ t)
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at heq
  have hg := tangent_conj Φ hΦ t
  have hg2 : coeff 2 (conj Φ hΦ t) = t := coeff_two_conj Φ hΦ t
  have h1 : coeff 3 (subst (conj Φ hΦ t) Φ) = coeff 3 (conj Φ hΦ t) + coeff 3 Φ := by
    rw [coeff_subst_eq_sum hg.1]
    simp [Finset.sum_range_succ, hΦ.1, hΦ.2, h2, coeff_pow_self_of_tangent hg]
  have h2' : coeff 3 (Φ * subst (conj Φ hΦ t) Φ) = t := by
    have htan := tangent_subst hg hΦ
    have hc2 : coeff 2 (subst (conj Φ hΦ t) Φ) = t := by
      rw [coeff_subst_eq_sum hg.1]
      simp [Finset.sum_range_succ, hΦ.1, hΦ.2, h2, hg2]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hΦ.1, hΦ.2, h2, htan.1, htan.2, hc2]
  rw [h1, h2'] at heq
  nlinarith

lemma conj_perturb {Φ Φ' : ℚ⟦X⟧} {n : ℕ} {c t : ℚ} (hn : 2 ≤ n)
    (hΦ : Tangent Φ) (hΦ' : Tangent Φ')
    (hlt : ∀ i ≤ n, coeff i Φ' = coeff i Φ)
    (heq : coeff (n + 1) Φ' = coeff (n + 1) Φ + c) :
    (∀ i ≤ n + 1, coeff i (conj Φ' hΦ' t) = coeff i (conj Φ hΦ t)) ∧
    coeff (n + 2) (conj Φ' hΦ' t) =
      coeff (n + 2) (conj Φ hΦ t) - ((n - 1 : ℕ) : ℚ) * t * c := by
  set g := conj Φ hΦ t
  set g' := conj Φ' hΦ' t
  have hg : Tangent g := tangent_conj Φ hΦ t
  have hg' : Tangent g' := tangent_conj Φ' hΦ' t
  have hle : ∀ i ≤ n + 1, coeff i g' = coeff i g := by
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases i with _ | _ | i
      · rw [coeff_zero_eq_constantCoeff, hg'.1, hg.1]
      · rw [hg'.2, hg.2]
      · have hceq := congrArg (coeff (i + 2)) (conj_eq Φ hΦ t)
        have hceq' := congrArg (coeff (i + 2)) (conj_eq Φ' hΦ' t)
        rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at hceq hceq'
        -- Show coeff (i+2) (Φ' * subst g' Φ') = coeff (i+2) (Φ * subst g Φ)
        have hprod : coeff (i + 2) (Φ' * subst g' Φ') = coeff (i + 2) (Φ * subst g Φ) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = 0
          · rw [hp1, coeff_zero_eq_constantCoeff, hΦ'.1, hΦ.1,
              zero_mul, zero_mul]
          · by_cases hp2 : p.2 = 0
            · rw [hp2, coeff_zero_eq_constantCoeff,
                (tangent_subst hg' hΦ').1, (tangent_subst hg hΦ).1, mul_zero, mul_zero]
            · have hp1_le : p.1 ≤ n := by omega
              have hp2_lt : p.2 < i + 2 := by omega
              have hp2_le : p.2 ≤ n := by omega
              rw [hlt p.1 hp1_le,
                coeff_subst_congr hg'.1 hg.1 (fun j hj => ih j (by omega) (by omega))
                  (fun j hj => hlt j (by omega)) p.2 le_rfl]
        -- Expand coeff (i+2) (subst g' Φ') - coeff (i+2) Φ'
        have hexp : ∀ (Ψ : ℚ⟦X⟧) (hΨ : Tangent Ψ) (w : ℚ⟦X⟧) (hw : Tangent w),
            coeff (i + 2) (subst w Ψ) - coeff (i + 2) Ψ =
            coeff (i + 2) w + ∑ d ∈ Finset.Ico 2 (i + 2), coeff d Ψ * coeff (i + 2) (w ^ d) := by
          intro Ψ hΨ w hw
          rw [coeff_subst_eq_sum hw.1, Finset.sum_range_succ]
          have h1 : Finset.range (i + 2) = insert 0 (insert 1 (Finset.Ico 2 (i + 2))) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          rw [coeff_zero_eq_constantCoeff, hΨ.1, zero_mul, hΨ.2, one_mul, pow_one,
            coeff_pow_self_of_tangent hw, mul_one]
          ring
        have hIco : ∑ d ∈ Finset.Ico 2 (i + 2), coeff d Φ' * coeff (i + 2) (g' ^ d) =
            ∑ d ∈ Finset.Ico 2 (i + 2), coeff d Φ * coeff (i + 2) (g ^ d) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_Ico] at hd
          rw [hlt d (by omega),
            coeff_pow_perturb (by omega : 2 ≤ i + 2) hg hg' (fun j hj => ih j hj (by omega)) d hd.1]
        have hsub' : coeff (i + 2) (subst g' Φ') - coeff (i + 2) Φ' =
            t * coeff (i + 2) (Φ' * subst g' Φ') := by linarith
        have hsub : coeff (i + 2) (subst g Φ) - coeff (i + 2) Φ =
            t * coeff (i + 2) (Φ * subst g Φ) := by linarith
        rw [hexp Φ' hΦ' g' hg', hIco, hprod] at hsub'
        rw [hexp Φ hΦ g hg] at hsub
        linarith
  refine ⟨hle, ?_⟩
  -- Now degree n + 2!
  have hceq := congrArg (coeff (n + 2)) (conj_eq Φ hΦ t)
  have hceq' := congrArg (coeff (n + 2)) (conj_eq Φ' hΦ' t)
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at hceq hceq'
  -- Step A: coeff (n+1) (subst g' Φ') = coeff (n+1) (subst g Φ) + c
  have hsf_n1 : coeff (n + 1) (subst g' Φ') = coeff (n + 1) (subst g Φ) + c := by
    rw [coeff_subst_eq_sum hg'.1, coeff_subst_eq_sum hg.1,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
    have hsum : ∑ d ∈ Finset.range (n + 1), coeff d Φ' * coeff (n + 1) (g' ^ d) =
        ∑ d ∈ Finset.range (n + 1), coeff d Φ * coeff (n + 1) (g ^ d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [hlt d (by omega), coeff_pow_congr (N := n + 1) hle d (n + 1) le_rfl]
    rw [hsum, heq, coeff_pow_self_of_tangent hg', coeff_pow_self_of_tangent hg]
    ring
  -- Step B: coeff (n+2) (Φ' * subst g' Φ') = coeff (n+2) (Φ * subst g Φ) + 2 * c
  have hprod : coeff (n + 2) (Φ' * subst g' Φ') = coeff (n + 2) (Φ * subst g Φ) + 2 * c := by
    rw [coeff_mul, coeff_mul]
    have hsplit : ∀ (u v : ℚ⟦X⟧), constantCoeff u = 0 → constantCoeff v = 0 →
        ∑ p ∈ Finset.antidiagonal (n + 2), coeff p.1 u * coeff p.2 v =
        coeff 1 u * coeff (n + 1) v + coeff (n + 1) u * coeff 1 v +
        ∑ p ∈ (Finset.antidiagonal (n + 2)).filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ n),
          coeff p.1 u * coeff p.2 v := by
      intro u v hu hv
      have hsub : Finset.antidiagonal (n + 2) =
          insert (0, n + 2) (insert (n + 2, 0) (insert (1, n + 1) (insert (n + 1, 1)
            ((Finset.antidiagonal (n + 2)).filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ n))))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
        omega
      conv_lhs => rw [hsub]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [coeff_zero_eq_constantCoeff, hu, hv, zero_mul, mul_zero, zero_add]
      ring
    rw [hsplit Φ' (subst g' Φ') hΦ'.1 (tangent_subst hg' hΦ').1,
      hsplit Φ (subst g Φ) hΦ.1 (tangent_subst hg hΦ).1]
    have hmid : ∑ p ∈ (Finset.antidiagonal (n + 2)).filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ n),
          coeff p.1 Φ' * coeff p.2 (subst g' Φ') =
        ∑ p ∈ (Finset.antidiagonal (n + 2)).filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ n),
          coeff p.1 Φ * coeff p.2 (subst g Φ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [hlt p.1 hp.2.2,
        coeff_subst_congr hg'.1 hg.1 (fun j hj => hle j (by omega))
          (fun j hj => hlt j (by omega)) p.2 le_rfl]
    rw [hΦ'.2, hΦ.2, hsf_n1, heq, (tangent_subst hg' hΦ').2, (tangent_subst hg hΦ).2, hmid]
    ring
  -- Step C: coeff (n+2) (subst g' Φ') - coeff (n+2) Φ'
  have hexp : ∀ (Ψ : ℚ⟦X⟧) (hΨ : Tangent Ψ) (w : ℚ⟦X⟧) (hw : Tangent w),
      coeff (n + 2) (subst w Ψ) - coeff (n + 2) Ψ =
      coeff (n + 2) w + coeff (n + 1) Ψ * (((n + 1 : ℕ) : ℚ) * coeff 2 w) +
      ∑ d ∈ Finset.Ico 2 (n + 1), coeff d Ψ * coeff (n + 2) (w ^ d) := by
    intro Ψ hΨ w hw
    rw [coeff_subst_eq_sum hw.1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [coeff_zero_eq_constantCoeff, hΨ.1, zero_mul, hΨ.2, one_mul, pow_one,
      coeff_pow_self_of_tangent hw, mul_one, coeff_pow_succ_of_tangent hw]
    ring
  have hIco : ∑ d ∈ Finset.Ico 2 (n + 1), coeff d Φ' * coeff (n + 2) (g' ^ d) =
      ∑ d ∈ Finset.Ico 2 (n + 1), coeff d Φ * coeff (n + 2) (g ^ d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    rw [hlt d (by omega),
      coeff_pow_perturb (by omega : 2 ≤ n + 2) hg hg' (fun j hj => hle j (by omega)) d hd.1]
  have hsub' : coeff (n + 2) (subst g' Φ') - coeff (n + 2) Φ' =
      t * coeff (n + 2) (Φ' * subst g' Φ') := by linarith
  have hsub : coeff (n + 2) (subst g Φ) - coeff (n + 2) Φ =
      t * coeff (n + 2) (Φ * subst g Φ) := by linarith
  rw [hexp Φ' hΦ' g' hg', coeff_two_conj Φ' hΦ' t] at hsub'
  rw [hexp Φ hΦ g hg, coeff_two_conj Φ hΦ t] at hsub
  rw [heq, hIco, hprod] at hsub'
  have hnat : (((n + 1 : ℕ) : ℚ) - 2) = ((n - 1 : ℕ) : ℚ) := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  linear_combination hsub' - hsub - t * c * hnat

/-! ### Part 5: Recursive construction of `Phi` and `Defines (conj Phi hPhi 1)` -/

def mkPhiTr (m : ℕ) (f : ∀ i, i < m + 3 → ℚ) : ℚ⟦X⟧ :=
  mk (fun i =>
    match i with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | j + 3 => if h : j + 3 < m + 3 then f (j + 3) h else 0)

lemma tangent_mkPhiTr (m : ℕ) (f : ∀ i, i < m + 3 → ℚ) : Tangent (mkPhiTr m f) := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]; simp [mkPhiTr]
  · simp [mkPhiTr]

def phiSeq : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | m + 3 =>
    let n := m + 2
    let Φ_tr := mkPhiTr m (fun i _ => phiSeq i)
    let g_tr := conj Φ_tr (tangent_mkPhiTr m _) ((2 : ℚ) ^ n)
    (coeff (n + 2) g_tr - (n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) g_tr) /
      (((n - 1 : ℕ) : ℚ) * (2 : ℚ) ^ n)
termination_by k => k

def Phi : ℚ⟦X⟧ := mk phiSeq

lemma tangent_Phi : Tangent Phi := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]; simp [Phi, phiSeq]
  · simp [Phi, phiSeq]

lemma coeff_two_Phi : coeff 2 Phi = 0 := by simp [Phi, phiSeq]

def PhiTr (n : ℕ) : ℚ⟦X⟧ := mk (fun i => if i ≤ n then phiSeq i else 0)

lemma tangent_PhiTr {n : ℕ} (hn : 1 ≤ n) : Tangent (PhiTr n) := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]; simp [PhiTr, phiSeq]
  · simp [PhiTr, hn, phiSeq]

lemma conj_congr {Φ₁ Φ₂ : ℚ⟦X⟧} (hΦ₁ : Tangent Φ₁) (hΦ₂ : Tangent Φ₂) (h : Φ₁ = Φ₂) (t : ℚ) :
    conj Φ₁ hΦ₁ t = conj Φ₂ hΦ₂ t := by
  subst h; rfl

lemma phiSeq_succ_eq {n : ℕ} (hn : 2 ≤ n) :
    phiSeq (n + 1) =
      (coeff (n + 2) (conj (PhiTr n) (tangent_PhiTr (by omega)) ((2 : ℚ) ^ n)) -
        (n : ℚ) * (2 : ℚ) ^ n *
          coeff (n + 1) (conj (PhiTr n) (tangent_PhiTr (by omega)) ((2 : ℚ) ^ n))) /
      (((n - 1 : ℕ) : ℚ) * (2 : ℚ) ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [phiSeq]
  have htr : mkPhiTr m (fun i _ => phiSeq i) = PhiTr (m + 2) := by
    ext i
    rcases i with _ | _ | _ | j
    · simp [mkPhiTr, PhiTr, phiSeq]
    · simp [mkPhiTr, PhiTr, phiSeq]
    · simp [mkPhiTr, PhiTr, phiSeq]
    · simp only [mkPhiTr, PhiTr, coeff_mk, Nat.lt_succ_iff]; rfl
  have hconj : conj (mkPhiTr m (fun i _ => phiSeq i)) (tangent_mkPhiTr m _) ((2 : ℚ) ^ (m + 2)) =
      conj (PhiTr (m + 2)) (tangent_PhiTr (by omega)) ((2 : ℚ) ^ (m + 2)) :=
    conj_congr _ _ htr _
  simp only [hconj]

lemma defines_conj_Phi : Defines (conj Phi tangent_Phi 1) := by
  refine ⟨tangent_conj Phi tangent_Phi 1, coeff_two_conj Phi tangent_Phi 1, ?_⟩
  intro n hn
  rw [iterate_conj_one]
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · norm_num
    rw [coeff_two_conj Phi tangent_Phi 2, coeff_three_conj_of_c2_zero Phi tangent_Phi coeff_two_Phi 2]
    norm_num
  · have hn' : 2 ≤ n := by omega
    have htr := tangent_PhiTr (n := n) (by omega)
    have hlt : ∀ i ≤ n, coeff i Phi = coeff i (PhiTr n) := by
      intro i hi; simp [Phi, PhiTr, hi]
    have heq : coeff (n + 1) Phi = coeff (n + 1) (PhiTr n) + phiSeq (n + 1) := by
      simp [Phi, PhiTr]
    have hpert := conj_perturb (t := (2 : ℚ) ^ n) hn' htr tangent_Phi hlt heq
    have h2n : ((2 ^ n : ℕ) : ℚ) = (2 : ℚ) ^ n := by push_cast; rfl
    rw [h2n, hpert.1 (n + 1) le_rfl, hpert.2, phiSeq_succ_eq hn']
    have hne1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
    ring

/-! ### Part 6: The 2-adic induction on `phiSeq` using shifted series `U` and `W` -/

lemma twoDiv_phiSeq_aux (n : ℕ) (hn : 2 ≤ n)
    (ih : ∀ k, 3 ≤ k → k ≤ n → TwoDiv (2 * (k - 1)) (((k - 2).factorial : ℚ) * phiSeq k)) :
    TwoDiv (2 * n) (((n - 1).factorial : ℚ) * phiSeq (n + 1)) := by
  set Φ_tr := PhiTr n
  have hΦ_tr : Tangent Φ_tr := tangent_PhiTr (by omega)
  set g_tr := conj Φ_tr hΦ_tr ((2 : ℚ) ^ n)
  have hg_tr : Tangent g_tr := tangent_conj Φ_tr hΦ_tr ((2 : ℚ) ^ n)
  -- Shifted series U = Φ_tr / X and W = g_tr / X
  set U : ℚ⟦X⟧ := mk (fun k => coeff (k + 1) Φ_tr)
  set W : ℚ⟦X⟧ := mk (fun k => coeff (k + 1) g_tr)
  have hXU : X * U = Φ_tr := by
    ext k
    rcases k with _ | k
    · simp [hΦ_tr.1]
    · simp [U]
  have hXW : X * W = g_tr := by
    ext k
    rcases k with _ | k
    · simp [hg_tr.1]
    · simp [W]
  have hU0 : coeff 0 U = 1 := by simp [U, hΦ_tr.2]
  have hU1 : coeff 1 U = 0 := by simp [U, Φ_tr, PhiTr, phiSeq]
  have hU_hi : ∀ k ≥ n, coeff k U = 0 := by
    intro k hk
    have : ¬ (k < n) := by omega
    simp [U, Φ_tr, PhiTr, this]
  have hU_td : ∀ k, 2 ≤ k → k ≤ n - 1 → TwoDiv (2 * k) (((k - 1).factorial : ℚ) * coeff k U) := by
    intro k hk1 hk2
    have hle : k + 1 ≤ n := by omega
    have hlt : k < n := by omega
    have hEq : coeff k U = phiSeq (k + 1) := by simp [U, Φ_tr, PhiTr, hlt]
    rw [hEq]
    simpa [Nat.add_sub_cancel] using ih (k + 1) (by omega) hle
  have hW0 : coeff 0 W = 1 := by simp [W, hg_tr.2]
  -- Core algebraic equation: (1 - C (2^n) * X * U) * (W * subst (X * W) U) = U
  set H : ℚ⟦X⟧ := W * subst (X * W) U
  have hH_eq : (1 - C ((2 : ℚ) ^ n) * X * U) * H = U := by
    have h1 := conj_eq Φ_tr hΦ_tr ((2 : ℚ) ^ n)
    have hsubst : subst g_tr Φ_tr = X * H := by
      rw [← hXU, subst_mul (hasSubst_of_cc0 hg_tr.1), subst_X (hasSubst_of_cc0 hg_tr.1), ← hXW]
      simp only [H, mul_assoc]
    rw [hsubst, ← hXU] at h1
    have h2 : X * ((1 - C ((2 : ℚ) ^ n) * X * U) * H) = X * U := by
      calc X * ((1 - C ((2 : ℚ) ^ n) * X * U) * H)
          = (1 - C ((2 : ℚ) ^ n) * (X * U)) * (X * H) := by ring
        _ = X * U := h1
    ext k
    have := congrArg (coeff (k + 1)) h2
    simpa [coeff_X_mul] using this
  -- Equation (A): D = H - U satisfies D = C (2^n) * X * U * (U + D)
  set D : ℚ⟦X⟧ := H - U
  have hD_eq : D = C ((2 : ℚ) ^ n) * X * U * (U + D) := by
    have h1 : H - C ((2 : ℚ) ^ n) * X * U * H = U := by
      simpa [sub_mul, one_mul] using hH_eq
    have h2 : U + D = H := by simp [D]
    rw [h2]
    linear_combination h1
  have hD0 : coeff 0 D = 0 := by
    rw [hD_eq, mul_assoc, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  -- First, TwoDiv bounds on U * U for 1 ≤ j ≤ n
  have hUU_td : ∀ j, 1 ≤ j → j ≤ n - 1 → TwoDiv (2 * j) (((j - 1).factorial : ℚ) * coeff j (U * U)) := by
    intro j hj1 hj2
    rw [coeff_mul, Finset.mul_sum]
    refine TwoDiv.sum _ _ _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only
    by_cases ha0 : a = 0
    · subst ha0
      have hb : b = j := by omega
      rw [hb]
      by_cases hj : j = 1
      · subst hj; rw [hU1, mul_zero, mul_zero]; exact TwoDiv.zero _
      · rw [hU0, one_mul]; exact hU_td j (by omega) hj2
    · by_cases hb0 : b = 0
      · subst hb0
        have ha : a = j := by omega
        rw [ha]
        by_cases hj : j = 1
        · subst hj; rw [hU1, zero_mul, mul_zero]; exact TwoDiv.zero _
        · rw [hU0, mul_one]; exact hU_td j (by omega) hj2
      · by_cases ha1 : a = 1
        · subst ha1; rw [hU1, zero_mul, mul_zero]; exact TwoDiv.zero _
        · by_cases hb1 : b = 1
          · subst hb1; rw [hU1, mul_zero, mul_zero]; exact TwoDiv.zero _
          · have := TwoDiv.mul_factorial (c := j - 1) (by omega : (a - 1) + (b - 1) ≤ j - 1)
              (hU_td a (by omega) (by omega)) (hU_td b (by omega) (by omega))
            simpa [show 2 * a + 2 * b = 2 * j by omega] using this
  have hUU_n : TwoDiv (2 * n) (((n - 2).factorial : ℚ) * coeff n (U * U)) := by
    rw [coeff_mul, Finset.mul_sum]
    refine TwoDiv.sum _ _ _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only
    by_cases ha0 : a = 0
    · subst ha0; have hb : b = n := by omega
      rw [hb, hU_hi n le_rfl, mul_zero, mul_zero]; exact TwoDiv.zero _
    · by_cases hb0 : b = 0
      · subst hb0; have ha : a = n := by omega
        rw [ha, hU_hi n le_rfl, zero_mul, mul_zero]; exact TwoDiv.zero _
      · by_cases ha1 : a = 1
        · subst ha1; rw [hU1, zero_mul, mul_zero]; exact TwoDiv.zero _
        · by_cases hb1 : b = 1
          · subst hb1; rw [hU1, mul_zero, mul_zero]; exact TwoDiv.zero _
          · have := TwoDiv.mul_factorial (c := n - 2) (by omega : (a - 1) + (b - 1) ≤ n - 2)
              (hU_td a (by omega) (by omega)) (hU_td b (by omega) (by omega))
            simpa [show 2 * a + 2 * b = 2 * n by omega] using this
  -- Next, TwoDiv bounds on D for 1 ≤ m ≤ n + 1
  have hD_td : ∀ m, 1 ≤ m → m ≤ n + 1 →
      TwoDiv (n + 2 * (m - 1)) ((((min (m - 2) (n - 2)).factorial : ℚ) * coeff m D)) := by
    intro m hm1 hm2
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      have hDm : coeff m D = (2 : ℚ) ^ n * (coeff (m - 1) (U * U) + coeff (m - 1) (U * D)) := by
        have h := congrArg (coeff m) hD_eq
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [mul_add, map_add] at h
        have h1 : coeff (m' + 1) (C ((2 : ℚ) ^ n) * X * U * U) =
            (2 : ℚ) ^ n * coeff m' (U * U) := by
          rw [show C ((2 : ℚ) ^ n) * X * U * U = C ((2 : ℚ) ^ n) * (X * (U * U)) by ring,
            coeff_C_mul, coeff_X_mul]
        have h2 : coeff (m' + 1) (C ((2 : ℚ) ^ n) * X * U * D) =
            (2 : ℚ) ^ n * coeff m' (U * D) := by
          rw [show C ((2 : ℚ) ^ n) * X * U * D = C ((2 : ℚ) ^ n) * (X * (U * D)) by ring,
            coeff_C_mul, coeff_X_mul]
        rw [h, h1, h2]
        simp [mul_add]
      rw [hDm, mul_add, mul_add]
      apply TwoDiv.add
      · -- Term 1: (min (m-2) (n-2))! * (2^n * coeff (m-1) (U * U))
        rw [show ((min (m - 2) (n - 2)).factorial : ℚ) * ((2 : ℚ) ^ n * coeff (m - 1) (U * U)) =
            (2 : ℚ) ^ n * (((min (m - 2) (n - 2)).factorial : ℚ) * coeff (m - 1) (U * U)) by ring]
        apply TwoDiv.mul_two_pow
        rcases eq_or_lt_of_le hm1 with rfl | hm2'
        · -- m = 1: coeff 0 (U * U) = 1
          simp only [Nat.sub_self, mul_zero]
          have : coeff 0 (U * U) = 1 := by simp [coeff_mul, hU0]
          rw [this, mul_one]; exact TwoDiv.natCast _
        · rcases eq_or_lt_of_le hm2 with rfl | hmlt
          · -- m = n + 1: m - 1 = n
            have hmin : min (n + 1 - 2) (n - 2) = n - 2 := by omega
            rw [hmin, Nat.add_sub_cancel]
            exact hUU_n
          · -- 2 ≤ m ≤ n: 1 ≤ m - 1 ≤ n - 1
            have hmin : min (m - 2) (n - 2) = m - 2 := by omega
            rw [hmin]
            simpa [show m - 1 - 1 = m - 2 by omega] using hUU_td (m - 1) (by omega) (by omega)
      · -- Term 2: (min (m-2) (n-2))! * (2^n * coeff (m-1) (U * D))
        rw [coeff_mul, Finset.mul_sum, Finset.mul_sum]
        refine TwoDiv.sum _ _ _ fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rcases p with ⟨a, b⟩
        dsimp only
        by_cases hb0 : b = 0
        · subst hb0; rw [hD0, mul_zero, mul_zero, mul_zero]; exact TwoDiv.zero _
        · have hb1 : 1 ≤ b := by omega
          have hbm : b < m := by omega
          have hbn : b ≤ n := by omega
          have hDb := ihm b hbm hb1 (by omega)
          have hmin_b : min (b - 2) (n - 2) = b - 2 := by omega
          rw [hmin_b] at hDb
          by_cases ha0 : a = 0
          · subst ha0
            have hb_eq : b = m - 1 := by omega
            have h1 : TwoDiv (n + (n + 2 * (b - 1)))
                ((2 : ℚ) ^ n * (((b - 2).factorial : ℚ) * coeff b D)) :=
              TwoDiv.mul_two_pow hDb
            have h2 := TwoDiv.of_factorial_dvd (b := min (m - 2) (n - 2)) (by omega)
              (show TwoDiv (n + (n + 2 * (b - 1)))
                (((b - 2).factorial : ℚ) * ((2 : ℚ) ^ n * (coeff 0 U * coeff b D))) by
                rw [hU0, one_mul]; simpa [mul_left_comm] using h1)
            exact h2.mono (by omega)
          · by_cases ha1 : a = 1
            · subst ha1; rw [hU1, zero_mul, mul_zero, mul_zero]; exact TwoDiv.zero _
            · have ha2 : 2 ≤ a := by omega
              have han : a ≤ n - 1 := by omega
              have hUa := hU_td a ha2 han
              have hmul := TwoDiv.mul_factorial (c := min (m - 2) (n - 2))
                (by omega : (a - 1) + (b - 2) ≤ min (m - 2) (n - 2)) hUa hDb
              have hmul2 := TwoDiv.mul_two_pow (k := n) hmul
              have heq : ((min (m - 2) (n - 2)).factorial : ℚ) *
                  ((2 : ℚ) ^ n * (coeff a U * coeff b D)) =
                  (2 : ℚ) ^ n * (((min (m - 2) (n - 2)).factorial : ℚ) * (coeff a U * coeff b D)) := by
                ring
              rw [heq]
              exact hmul2.mono (by omega)
  -- Equation (B): express coeff m W in terms of coeff m D and lower coeffs of W
  have hW_eq : ∀ m, 1 ≤ m → m ≤ n + 1 →
      coeff m W = coeff m D -
        ∑ k ∈ Finset.Ico 2 (min m n), coeff k U * coeff (m - k) (W ^ (k + 1)) := by
    intro m hm1 hm2
    -- Expand H = W * subst (X * W) U at degree m
    have hH_m : coeff m H = coeff m W + coeff m U +
        ∑ k ∈ Finset.Ico 2 (min m n), coeff k U * coeff (m - k) (W ^ (k + 1)) := by
      have hH_def : H = W * subst (X * W) U := rfl
      rw [hH_def]
      -- Compute coeff m (W * subst (X * W) U) = coeff m (subst (X * W) (X * U) / X)
      -- Directly: subst (X * W) U = ∑_{k < n} C (coeff k U) * (X * W)^k (up to degree m)
      have hU_sum : ∀ j ≤ m, coeff j (subst (X * W) U) =
          ∑ k ∈ Finset.range n, coeff k U * coeff j ((X * W) ^ k) := by
        intro j hj
        rw [coeff_subst_eq_sum (by simp)]
        have h1 : ∀ k ≥ n, coeff k U * coeff j ((X * W) ^ k) = 0 := by
          intro k hk; rw [hU_hi k hk, zero_mul]
        have h2 : ∀ k ≥ j + 1, coeff k U * coeff j ((X * W) ^ k) = 0 := by
          intro k hk; rw [coeff_pow_eq_zero_of_lt (by simp) (by omega), mul_zero]
        rw [Finset.sum_subset (Finset.range_mono (le_max_left (j + 1) n)) (fun k _ hk => h2 k (by
          simp only [Finset.mem_range] at hk; omega)),
          ← Finset.sum_subset (Finset.range_mono (le_max_right (j + 1) n)) (fun k _ hk => h1 k (by
          simp only [Finset.mem_range] at hk; omega))]
      have hXW_sum : coeff m (W * subst (X * W) U) =
          ∑ k ∈ Finset.range n, coeff k U * coeff m (X ^ k * W ^ (k + 1)) := by
        rw [coeff_mul]
        have hsub : ∀ p ∈ Finset.antidiagonal m,
            coeff p.1 W * coeff p.2 (subst (X * W) U) =
            ∑ k ∈ Finset.range n, coeff k U * (coeff p.1 W * coeff p.2 ((X * W) ^ k)) := by
          intro p hp
          rw [Finset.mem_antidiagonal] at hp
          rw [hU_sum p.2 (by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, ← coeff_mul]
        congr 2
        rw [mul_pow, pow_succ']
        ring
      rw [hXW_sum]
      -- Simplify coeff m (X^k * W^(k+1))
      have hterm : ∀ k, coeff m (X ^ k * W ^ (k + 1)) =
          if k ≤ m then coeff (m - k) (W ^ (k + 1)) else 0 := by
        intro k
        rw [coeff_X_pow_mul']
      simp_rw [hterm]
      -- Split range n into 0, 1, Ico 2 (min m n), and ≥ min m n
      have h01 : Finset.range n =
          insert 0 (insert 1 (Finset.Ico 2 n)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [hU0, one_mul, hU1, zero_mul, zero_add]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_one]
      -- Now split Ico 2 n into Ico 2 (min m n) and Ico (max 2 (min m n)) n
      have hsplit : Finset.Ico 2 n =
          Finset.Ico 2 (min m n) ∪ Finset.Ico (max 2 (min m n)) n := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 2 (min m n)) (Finset.Ico (max 2 (min m n)) n) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hleft : ∑ k ∈ Finset.Ico 2 (min m n),
          coeff k U * (if k ≤ m then coeff (m - k) (W ^ (k + 1)) else 0) =
          ∑ k ∈ Finset.Ico 2 (min m n), coeff k U * coeff (m - k) (W ^ (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        simp [show k ≤ m by omega]
      have hright : ∑ k ∈ Finset.Ico (max 2 (min m n)) n,
          coeff k U * (if k ≤ m then coeff (m - k) (W ^ (k + 1)) else 0) = coeff m U := by
        by_cases hmn : m < n
        · by_cases hm2' : 2 ≤ m
          · have hmax : max 2 (min m n) = m := by omega
            rw [hmax, Finset.sum_eq_single m]
            · have hWm0 : coeff 0 (W ^ (m + 1)) = 1 := by
                rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hW0, one_pow]
              simp [hWm0]
            · intro k hk hne
              rw [Finset.mem_Ico] at hk
              simp [show ¬ (k ≤ m) by omega]
            · intro hm_not; simp only [Finset.mem_Ico] at hm_not; omega
          · have hm_eq : m = 1 := by omega
            subst hm_eq
            have hmax : max 2 (min 1 n) = 2 := by omega
            rw [hmax, hU1]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            simp [show ¬ (k ≤ 1) by omega]
        · have hmax : max 2 (min m n) = n := by omega
          rw [hmax, Finset.Ico_self, Finset.sum_empty, hU_hi m (by omega)]
      rw [hleft, hright]
      ring
    have hD_m : coeff m D = coeff m H - coeff m U := by simp [D]
    linarith
  -- Helper: if W satisfies TwoDiv up to M ≤ n, then so does W^r for every r
  have hW_pow_td : ∀ M, M ≤ n →
      (∀ j, 1 ≤ j → j ≤ M → TwoDiv (n + 2 * (j - 1)) (((j - 2).factorial : ℚ) * coeff j W)) →
      ∀ r j, 1 ≤ j → j ≤ M → TwoDiv (n + 2 * (j - 1)) (((j - 2).factorial : ℚ) * coeff j (W ^ r)) := by
    intro M hMn hW_le r
    induction r with
    | zero =>
      intro j hj1 _
      have : coeff j (1 : ℚ⟦X⟧) = 0 := by simp [show j ≠ 0 by omega]
      rw [pow_zero, this, mul_zero]; exact TwoDiv.zero _
    | succ r ihr =>
      intro j hj1 hjM
      rw [pow_succ, coeff_mul, Finset.mul_sum]
      refine TwoDiv.sum _ _ _ fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases p with ⟨a, b⟩
      dsimp only
      by_cases ha0 : a = 0
      · subst ha0
        have hb : b = j := by omega
        rw [hb]
        have hWr0 : coeff 0 (W ^ r) = 1 := by
          rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hW0, one_pow]
        rw [hWr0, one_mul]
        exact hW_le j hj1 hjM
      · by_cases hb0 : b = 0
        · subst hb0
          have ha : a = j := by omega
          rw [ha]
          rw [hW0, mul_one]
          exact ihr j hj1 hjM
        · have hmul := TwoDiv.mul_factorial (c := j - 2) (by omega : (a - 2) + (b - 2) ≤ j - 2)
            (ihr a (by omega) (by omega)) (hW_le b (by omega) (by omega))
          exact hmul.mono (by omega)
  -- Induction on m (1 ≤ m ≤ n + 1) for TwoDiv on coeff m W!
  have hW_td : ∀ m, 1 ≤ m → m ≤ n + 1 →
      TwoDiv (n + 2 * (m - 1)) ((((min (m - 2) (n - 2)).factorial : ℚ) * coeff m W)) := by
    intro m hm1 hm2
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      rw [hW_eq m hm1 hm2, mul_sub]
      apply TwoDiv.sub
      · exact hD_td m hm1 hm2
      · rw [Finset.mul_sum]
        refine TwoDiv.sum _ _ _ fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hW_le : ∀ j, 1 ≤ j → j ≤ m - 1 →
            TwoDiv (n + 2 * (j - 1)) (((j - 2).factorial : ℚ) * coeff j W) := by
          intro j hj1 hjm
          have h := ihm j (by omega) hj1 (by omega)
          have hmin : min (j - 2) (n - 2) = j - 2 := by omega
          rwa [hmin] at h
        have hUk := hU_td k hk.1 (by omega)
        have hWmk := hW_pow_td (m - 1) (by omega) hW_le (k + 1) (m - k) (by omega) (by omega)
        have hfac_le : (k - 1) + (m - k - 2) ≤ min (m - 2) (n - 2) := by omega
        have hmul := TwoDiv.mul_factorial hfac_le hUk hWmk
        exact hmul.mono (by omega)
  -- Extract m = n and m = n + 1!
  have hWn : TwoDiv (3 * n - 2) (((n - 2).factorial : ℚ) * coeff (n + 1) g_tr) := by
    have h := hW_td n (by omega) (by omega)
    have hmin : min (n - 2) (n - 2) = n - 2 := min_self _
    have hcoeff : coeff n W = coeff (n + 1) g_tr := by simp [W]
    rw [hmin, hcoeff] at h
    exact h.mono (by omega)
  have hWn1 : TwoDiv (3 * n) (((n - 2).factorial : ℚ) * coeff (n + 2) g_tr) := by
    have h := hW_td (n + 1) (by omega) le_rfl
    have hmin : min (n + 1 - 2) (n - 2) = n - 2 := by omega
    have hcoeff : coeff (n + 1) W = coeff (n + 2) g_tr := by simp [W]
    rw [hmin, hcoeff] at h
    exact h.mono (by omega)
  have hRHS : TwoDiv (3 * n) (((n - 2).factorial : ℚ) *
      (coeff (n + 2) g_tr - (n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) g_tr)) := by
    rw [mul_sub]
    apply TwoDiv.sub hWn1
    have h1 := TwoDiv.mul_two_pow (k := n) (TwoDiv.mul_nat n hWn)
    have heq : ((n - 2).factorial : ℚ) * ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) g_tr) =
        (2 : ℚ) ^ n * ((n : ℚ) * (((n - 2).factorial : ℚ) * coeff (n + 1) g_tr)) := by ring
    rw [heq]
    exact h1.mono (by omega)
  -- Divide by 2^n and absorb (n - 1) into (n - 2)! to get (n - 1)!
  have hdiv := TwoDiv.div_two_pow (e := 2 * n) (k := n) (by simpa [show 2 * n + n = 3 * n by omega] using hRHS)
  have hphi_eq : ((n - 1).factorial : ℚ) * phiSeq (n + 1) =
      ((n - 2).factorial : ℚ) *
        (coeff (n + 2) g_tr - (n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) g_tr) / (2 : ℚ) ^ n := by
    rw [phiSeq_succ_eq hn]
    have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [Nat.factorial_succ]
    have hne1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    simp only [g_tr, Φ_tr]
    rw [hfac]
    push_cast
    field_simp
  rw [hphi_eq]
  exact hdiv

lemma twoDiv_phiSeq_factorial (k : ℕ) (hk : 3 ≤ k) :
    TwoDiv (2 * (k - 1)) (((k - 2).factorial : ℚ) * phiSeq k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn : 2 ≤ n := by omega
    simpa [Nat.add_sub_cancel] using
      twoDiv_phiSeq_aux n hn (fun j hj1 hj2 => ih j (by omega) hj1)

lemma twoDiv_one_phiSeq (k : ℕ) (hk : 2 ≤ k) : TwoDiv 1 (phiSeq k) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp [phiSeq, TwoDiv.zero]
  · have h := twoDiv_phiSeq_factorial k hk3
    have h1 := TwoDiv.of_mul_factorial (e := 2 * (k - 1)) (m := k - 2) (by omega) h
    exact h1.mono (by omega)

/-! ### Part 7: Parity of `f_Φ = conj Phi tangent_Phi 1` and final theorem -/

lemma twoDiv_conj_Phi_sub_one (k : ℕ) (hk : 1 ≤ k) :
    TwoDiv 1 (coeff k (conj Phi tangent_Phi 1) - 1) := by
  set f := conj Phi tangent_Phi 1
  have hf : Tangent f := tangent_conj Phi tangent_Phi 1
  have hPhi_td1 : ∀ j ≥ 2, TwoDiv 1 (coeff j Phi) := fun j hj => by
    simpa [Phi] using twoDiv_one_phiSeq j hj
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hf.2, sub_self]; exact TwoDiv.zero 1
    · have hf_td0 : ∀ j < k, TwoDiv 0 (coeff j f) := by
        intro j hj
        rcases j with _ | j
        · rw [coeff_zero_eq_constantCoeff, hf.1]; exact TwoDiv.zero 0
        · have h1 := (ih (j + 1) hj (by omega)).mono (show 0 ≤ 1 by omega)
          have := h1.add TwoDiv.one_zero
          simpa using this
      -- Powers of f have TwoDiv 0 for all coeffs < k, and for d ≥ 2 also at coeff k!
      have hpow_td0 : ∀ d j, j < k → TwoDiv 0 (coeff j (f ^ d)) := by
        intro d
        induction d with
        | zero =>
          intro j _
          by_cases hj : j = 0
          · subst hj; simp [TwoDiv.one_zero]
          · simp [hj, TwoDiv.zero]
        | succ d ihd =>
          intro j hj
          rw [pow_succ, coeff_mul]
          exact TwoDiv.sum _ _ _ fun p hp => by
            rw [Finset.mem_antidiagonal] at hp
            exact (ihd p.1 (by omega)).mul (hf_td0 p.2 (by omega))
      have hpow_k_td0 : ∀ d ≥ 2, TwoDiv 0 (coeff k (f ^ d)) := by
        intro d hd
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [pow_succ, coeff_mul]
        exact TwoDiv.sum _ _ _ fun p hp => by
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = 0
          · rw [hp1, coeff_pow_eq_zero_of_lt hf.1 (by omega), zero_mul]; exact TwoDiv.zero 0
          · by_cases hp2 : p.2 = 0
            · rw [hp2, coeff_zero_eq_constantCoeff, hf.1, mul_zero]; exact TwoDiv.zero 0
            · exact (hpow_td0 d' p.1 (by omega)).mul (hf_td0 p.2 (by omega))
      -- Helper: for 1 ≤ j < k, TwoDiv 1 (coeff j (subst f Phi) - 1)
      have hsf_lt : ∀ j, 1 ≤ j → j < k → TwoDiv 1 (coeff j (subst f Phi) - 1) := by
        intro j hj1 hjk
        rw [coeff_subst_eq_sum hf.1]
        have hsplit : Finset.range (j + 1) = insert 0 (insert 1 (Finset.Ico 2 (j + 1))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        rw [coeff_zero_eq_constantCoeff, tangent_Phi.1, zero_mul, zero_add,
          tangent_Phi.2, one_mul, pow_one]
        have hsum1 : TwoDiv 1 (∑ d ∈ Finset.Ico 2 (j + 1), coeff d Phi * coeff j (f ^ d)) := by
          refine TwoDiv.sum _ _ _ fun d hd => ?_
          rw [Finset.mem_Ico] at hd
          simpa using (hPhi_td1 d hd.1).mul (hpow_td0 d j hjk)
        have h1 := ih j hjk hj1
        convert h1.add hsum1 using 1
        ring
      -- Now evaluate conj_eq Phi tangent_Phi 1 at degree k!
      have heq := congrArg (coeff k) (conj_eq Phi tangent_Phi 1)
      rw [sub_mul, one_mul, map_one, one_mul, map_sub] at heq
      -- coeff k (subst f Phi) = coeff k f + (TwoDiv 1)
      have hsf_k : TwoDiv 1 (coeff k (subst f Phi) - coeff k f) := by
        rw [coeff_subst_eq_sum hf.1]
        have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        rw [coeff_zero_eq_constantCoeff, tangent_Phi.1, zero_mul, zero_add,
          tangent_Phi.2, one_mul, pow_one, add_sub_cancel_left]
        refine TwoDiv.sum _ _ _ fun d hd => ?_
        rw [Finset.mem_Ico] at hd
        simpa using (hPhi_td1 d hd.1).mul (hpow_k_td0 d hd.1)
      -- coeff k (Phi * subst f Phi) - 1 has TwoDiv 1
      have hprod_k : TwoDiv 1 (coeff k (Phi * subst f Phi) - 1) := by
        rw [coeff_mul]
        have hsplit : Finset.antidiagonal k =
            insert (0, k) (insert (k, 0) (insert (1, k - 1)
              ((Finset.antidiagonal k).filter (fun p => 2 ≤ p.1 ∧ p.1 < k)))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
          omega
        rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp)]
        simp only [coeff_zero_eq_constantCoeff, tangent_Phi.1, (tangent_subst hf tangent_Phi).1,
          tangent_Phi.2, zero_mul, mul_zero, zero_add, one_mul]
        have hrest : TwoDiv 1 (∑ p ∈ (Finset.antidiagonal k).filter (fun p => 2 ≤ p.1 ∧ p.1 < k),
            coeff p.1 Phi * coeff p.2 (subst f Phi)) := by
          refine TwoDiv.sum _ _ _ fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          have hp2_0 : TwoDiv 0 (coeff p.2 (subst f Phi)) := by
            have h1 := (hsf_lt p.2 (by omega) (by omega)).mono (show 0 ≤ 1 by omega)
            simpa using h1.add TwoDiv.one_zero
          simpa using (hPhi_td1 p.1 hp.2.1).mul hp2_0
        have h1 := hsf_lt (k - 1) (by omega) (by omega)
        convert h1.add hrest using 1
        ring
      -- Combine: coeff k f - 1 = coeff k Phi + (coeff k (Phi * subst f Phi) - 1) - (coeff k (subst f Phi) - coeff k f)
      have hcomb : coeff k f - 1 =
          coeff k Phi + (coeff k (Phi * subst f Phi) - 1) - (coeff k (subst f Phi) - coeff k f) := by
        linarith
      rw [hcomb]
      exact ((hPhi_td1 k hk2).add hprod_k).sub hsf_k

end

end OEIS_A393870_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a393870.main := by
  constructor
  · refine ⟨OEIS_A393870_Proof.f₀, OEIS_A393870_Proof.defines_f₀, ?_⟩
    intro g hg
    exact OEIS_A393870_Proof.defines_unique hg OEIS_A393870_Proof.defines_f₀
  · intro f hf k
    have hf_eq : f = OEIS_A393870_Proof.f₀ :=
      OEIS_A393870_Proof.defines_unique hf OEIS_A393870_Proof.defines_f₀
    have hconj_eq : OMA.S_oeis_a393870.Defines
        (OEIS_A393870_Proof.conj OEIS_A393870_Proof.Phi OEIS_A393870_Proof.tangent_Phi 1) :=
      OEIS_A393870_Proof.defines_conj_Phi
    have hfeq2 : f = OEIS_A393870_Proof.conj OEIS_A393870_Proof.Phi
        OEIS_A393870_Proof.tangent_Phi 1 :=
      OEIS_A393870_Proof.defines_unique hf hconj_eq
    have hd : OEIS_A393870_Proof.Dyadic (PowerSeries.coeff (k + 1) f) := by
      rw [hf_eq, OEIS_A393870_Proof.f₀, PowerSeries.coeff_mk]
      exact OEIS_A393870_Proof.dyadic_fSeq (k + 1)
    have ht : OEIS_A393870_Proof.TwoDiv 1 (PowerSeries.coeff (k + 1) f - 1) := by
      rw [hfeq2]
      exact OEIS_A393870_Proof.twoDiv_conj_Phi_sub_one (k + 1) (Nat.succ_pos k)
    exact OEIS_A393870_Proof.odd_int_of_dyadic_twoDiv hd ht
