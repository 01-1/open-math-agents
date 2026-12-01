import OMAStatements.S_mo_409374
import Mathlib

open OMA.S_mo_409374

private noncomputable def symW (a b c : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, 0 => 2 * a * b * symW a b c k 1 + c * symW a b c k 0
  | k + 1, n + 1 => symW a b c k n + a * b * symW a b c k (n + 2) + c * symW a b c k (n + 1)

private lemma symW_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ k n : ℕ, 0 ≤ symW a b c k n
  | 0, 0 => by simp [symW]
  | 0, n + 1 => by simp [symW]
  | k + 1, 0 => by
      simp only [symW]
      have h1 := symW_nonneg ha hb hc k 1
      have h0 := symW_nonneg ha hb hc k 0
      positivity
  | k + 1, n + 1 => by
      simp only [symW]
      have hn := symW_nonneg ha hb hc k n
      have hn2 := symW_nonneg ha hb hc k (n + 2)
      have hn1 := symW_nonneg ha hb hc k (n + 1)
      positivity

private lemma symW_eq_zero {a b c : ℝ} :
    ∀ k n : ℕ, k < n → symW a b c k n = 0
  | 0, n, hn => by simp [symW, show n ≠ 0 by omega]
  | k + 1, 0, hn => by omega
  | k + 1, n + 1, hn => by
      simp only [symW]
      rw [symW_eq_zero k n (by omega), symW_eq_zero k (n + 2) (by omega),
        symW_eq_zero k (n + 1) (by omega)]
      ring

private noncomputable def walkW (a b c : ℝ) (k : ℕ) (z : ℤ) : ℝ :=
  (if 0 ≤ z then a ^ z.natAbs else b ^ z.natAbs) * symW a b c k z.natAbs

private lemma walkW_eq_zero {a b c : ℝ} {k : ℕ} {z : ℤ} (hz : k < z.natAbs) :
    walkW a b c k z = 0 := by
  simp only [walkW, symW_eq_zero k z.natAbs hz, mul_zero]

private lemma walkW_succ (a b c : ℝ) (k : ℕ) (z : ℤ) :
    walkW a b c (k + 1) z =
      a * walkW a b c k (z - 1) + b * walkW a b c k (z + 1) + c * walkW a b c k z := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rcases n with _ | n
    · simp only [walkW, Int.ofNat_zero, le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero, one_mul,
        symW]
      simp
      ring
    · simp only [walkW]
      have h0 : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
      have hm1 : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1 := by omega
      have hp1 : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) + 1 := by omega
      have ha0 : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      have ham1 : (((n + 1 : ℕ) : ℤ) - 1).natAbs = n := by omega
      have hap1 : (((n + 1 : ℕ) : ℤ) + 1).natAbs = n + 2 := by omega
      simp only [h0, hm1, hp1, ↓reduceIte, ha0, ham1, hap1]
      rw [symW]
      rw [show a ^ (n + 1) = a * a ^ n by rw [pow_succ']]
      rw [show a ^ (n + 2) = a * a ^ n * a by rw [pow_succ', pow_succ']; ring]
      ring
  · rcases n with _ | n
    · simp only [walkW, Int.ofNat_zero, neg_zero, le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero,
        one_mul, symW]
      simp
      ring
    · simp only [walkW]
      have h0 : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      have hm1 : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) - 1 := by omega
      have ha0 : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      have ham1 : (-((n + 1 : ℕ) : ℤ) - 1).natAbs = n + 2 := by omega
      have hap1 : (-((n + 1 : ℕ) : ℤ) + 1).natAbs = n := by omega
      have hcoeff : (if 0 ≤ -((n + 1 : ℕ) : ℤ) + 1 then a ^ n else b ^ n) = b ^ n := by
        rcases n with _ | n
        · simp
        · rw [if_neg (by omega)]
      simp only [h0, hm1, ↓reduceIte, ha0, ham1, hap1, hcoeff]
      rw [symW]
      rw [show b ^ (n + 1) = b * b ^ n by rw [pow_succ']]
      rw [show b ^ (n + 2) = b * b ^ n * b by rw [pow_succ', pow_succ']; ring]
      ring

private lemma iterate_advance (a b c : ℝ) (k : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    ((advance a b c ^ k) f) z =
      ∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), walkW a b c k i * f (z + i) := by
  induction k generalizing f with
  | zero =>
    simp [walkW, symW]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih (advance a b c f)]
    simp only [advance, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit :
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          walkW a b c k i * (a * f (z + i + 1) + b * f (z + i - 1) + c * f (z + i))) =
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), a * walkW a b c k i * f (z + (i + 1))) +
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), b * walkW a b c k i * f (z + (i - 1))) +
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), c * walkW a b c k i * f (z + i)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
    rw [hsplit]
    have hs1 :
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), a * walkW a b c k i * f (z + (i + 1))) =
        ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          a * walkW a b c k (j - 1) * f (z + j) := by
      have hbij :
          (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), a * walkW a b c k i * f (z + (i + 1))) =
          ∑ j ∈ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) + 1),
            a * walkW a b c k (j - 1) * f (z + j) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro i _; simp
      rw [hbij]
      refine Finset.sum_subset (fun j hj => ?_) (fun j hj hjn => ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj hjn
        rw [walkW_eq_zero (by omega), mul_zero, zero_mul]
    have hs2 :
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), b * walkW a b c k i * f (z + (i - 1))) =
        ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          b * walkW a b c k (j + 1) * f (z + j) := by
      have hbij :
          (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), b * walkW a b c k i * f (z + (i - 1))) =
          ∑ j ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) - 1),
            b * walkW a b c k (j + 1) * f (z + j) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro i _; simp
      rw [hbij]
      refine Finset.sum_subset (fun j hj => ?_) (fun j hj hjn => ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj hjn
        rw [walkW_eq_zero (by omega), mul_zero, zero_mul]
    have hs3 :
        (∑ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), c * walkW a b c k i * f (z + i)) =
        ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          c * walkW a b c k j * f (z + j) := by
      refine Finset.sum_subset (fun j hj => ?_) (fun j hj hjn => ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj hjn
        rw [walkW_eq_zero (by omega), mul_zero, zero_mul]
    rw [hs1, hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [walkW_succ]
    ring

private lemma advance_score_sub {a b c : ℝ} (hsum : a + b + c = 1) (z : ℤ) :
    advance a b c score z - score z =
      if z = 0 then a - b else if z = 1 then -b else if z = -1 then a else 0 := by
  simp only [advance, LinearMap.coe_mk, AddHom.coe_mk, score]
  split_ifs <;> first | omega | linarith

private lemma iterate_advance_step_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a) (hsum : a + b + c = 1)
    (k : ℕ) :
    ((advance a b c ^ k) score) 0 ≤ ((advance a b c ^ (k + 1)) score) 0 := by
  have hdiff : ((advance a b c ^ (k + 1)) score) 0 - ((advance a b c ^ k) score) 0 =
      ((advance a b c ^ k) (advance a b c score - score)) 0 := by
    rw [pow_succ, Module.End.mul_apply, map_sub]
    rfl
  rw [← sub_nonneg, hdiff, iterate_advance]
  rcases k with _ | k
  · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, walkW,
      le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero, one_mul, symW, zero_add, Pi.sub_apply]
    rw [advance_score_sub hsum 0]
    simp; linarith
  · have hsub : ∀ i ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
        i ∉ ({-1, 0, 1} : Finset ℤ) →
        walkW a b c (k + 1) i * (advance a b c score - score) (0 + i) = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp only [zero_add, Pi.sub_apply, advance_score_sub hsum i]
      rw [if_neg hi.2.1, if_neg hi.2.2, if_neg hi.1, mul_zero]
    have hsubset : ({-1, 0, 1} : Finset ℤ) ⊆
        Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_subset hsubset hsub]
    have hm1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
    have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    rw [Finset.sum_insert hm1, Finset.sum_insert h01, Finset.sum_singleton]
    simp only [zero_add, Pi.sub_apply, advance_score_sub hsum]
    have hneg1 : (-1 : ℤ) ≠ 0 ∧ (-1 : ℤ) ≠ 1 := by omega
    have hpos1 : (1 : ℤ) ≠ 0 := by omega
    simp only [hneg1.1, hneg1.2, hpos1, ↓reduceIte]
    have hw1 : walkW a b c (k + 1) 1 = a * symW a b c (k + 1) 1 := by
      simp [walkW]
    have hwm1 : walkW a b c (k + 1) (-1) = b * symW a b c (k + 1) 1 := by
      simp [walkW]
    have hw0 : walkW a b c (k + 1) 0 = symW a b c (k + 1) 0 := by
      simp [walkW]
    rw [hw1, hwm1, hw0]
    have hval : b * symW a b c (k + 1) 1 * a + symW a b c (k + 1) 0 * (a - b) +
        a * symW a b c (k + 1) 1 * -b = (a - b) * symW a b c (k + 1) 0 := by ring
    rw [← add_assoc, hval]
    exact mul_nonneg (by linarith) (symW_nonneg ha hb hc (k + 1) 0)

theorem OMA.solution : type_of% @OMA.S_mo_409374.main := by
  intro p q k hq hqp hp hk
  set a := p * (1 - q)
  set b := (1 - p) * q
  set c := p * q + (1 - p) * (1 - q)
  have ha : 0 ≤ a := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ b := mul_nonneg (by linarith) hq
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (by linarith) hq) (mul_nonneg (by linarith) (by linarith))
  have hab : b ≤ a := by simp only [a, b]; nlinarith
  have hsum : a + b + c = 1 := by simp only [a, b, c]; ring
  have h1 : p - q = ((advance a b c ^ 1) score) 0 := by
    simp only [pow_one, advance, LinearMap.coe_mk, AddHom.coe_mk, score]
    norm_num
    simp only [a, b]
    ring
  rw [h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp [advantage, a, b, c]
  | succ m ih =>
    simpa [advantage, a, b, c, Nat.add_assoc] using
      le_trans ih (iterate_advance_step_nonneg ha hb hc hab hsum (m + 1))
