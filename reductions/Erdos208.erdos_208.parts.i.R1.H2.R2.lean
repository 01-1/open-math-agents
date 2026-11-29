import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

-- Reduction Erdos208.erdos_208.parts.i.R1.H2.R2 of step Erdos208.erdos_208.parts.i.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 208 (i), squarefree gaps: the exponents `k ≤ 2` proved, the rest split at `k = 5`

`H2` of `Erdos208.erdos_208.parts.i.R1` asks, for every `k ≥ 1`, that every large `x` has a
squarefree `y > x` with `(y - x) ^ k ≤ x`, i.e. squarefree numbers have gaps at most `x ^ (1/k)`.

* `k ≤ 2` is proved here (`k_le_two`). For `x ≥ 4000` put `L = ⌊√x⌋` and `D = ⌊√(x + L)⌋`.
  If no `y ∈ (x, x + L]` were squarefree, each such `y` would be divisible by `p²` for a prime
  `p ≤ D`, and an interval of length `L` has at most `L / p² + 1` multiples of `p²`. Hence
  `L ≤ L (1/4 + 1/9 + ∑_{d ≥ 5} 1/d²) + π(D) ≤ L (1/4 + 1/9 + 1/4) + D/3 + 3`, using the telescoping
  bound `∑_{d ≥ 5} 1/d² ≤ 1/4` and `π(D) ≤ D/3 + 3` (Mathlib's `primeCounting'_add_le` with
  modulus 6). Since `D ≤ L + 1`, this gives `L ≤ 60`, contradicting `L ≥ 61`.
* `H1` (`k = 3, 4`): known. Gaps `≪ x^{1/5} log x` (Filaseta and Trifonov, 1992) give `k = 4`,
  hence `k = 3` (already Roth's `x^{1/4} log x`, 1951, gives `k = 3`).
* `H2` (`k ≥ 5`): open: it carries the full strength of the problem (gaps `≪ x^ε` for every `ε > 0`).
-/

open Finset

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2

/-- Exponents `3 ≤ k ≤ 4` (Filaseta–Trifonov). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x

/-- Exponents `k ≥ 5` (open). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x

/-- multiples of `m` in `(x, x + L]` -/
lemma card_mult_le (x L m : ℕ) (hm : 0 < m) :
    #{n ∈ Ioc x (x + L) | m ∣ n} ≤ L / m + 1 := by
  have h1 : #{n ∈ Ioc x (x + L) | m ∣ n} = (x + L) / m - x / m := by
    have hsplit : Ioc 0 (x + L) = Ioc 0 x ∪ Ioc x (x + L) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x L)).symm
    have hdisj : Disjoint (Ioc 0 x) (Ioc x (x + L)) := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_Ioc] at ha hb; omega
    have := Nat.Ioc_filter_dvd_card_eq_div (x + L) m
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj),
      Nat.Ioc_filter_dvd_card_eq_div] at this
    omega
  rw [h1]
  have a1 := Nat.div_add_mod (x + L) m
  have a2 := Nat.div_add_mod x m
  have a3 := Nat.div_add_mod L m
  have b1 := Nat.mod_lt (x + L) hm
  have b2 := Nat.mod_lt x hm
  have b3 := Nat.mod_lt L hm
  have key : (x + L) / m < x / m + L / m + 2 := by
    have c1 := Nat.div_mul_le_self (x + L) m
    have hlt : (x + L) / m * m < (x / m + L / m + 2) * m := by
      have e : (x / m + L / m + 2) * m = m * (x / m) + m * (L / m) + 2 * m := by ring
      rw [e]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  clear a1 a2 a3 b1 b2 b3 h1
  generalize (x + L) / m = A at key ⊢
  generalize x / m = B at key ⊢
  generalize L / m = C at key ⊢
  omega

/-- `∑_{d=5}^{n+4} 1/d² ≤ 1/4 - 1/(n+4)` -/
lemma tele (n : ℕ) :
    ∑ d ∈ Ico 5 (n + 5), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 4 - 1 / ((n : ℝ) + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 5 = (n + 5) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h : (1 : ℝ) / ((n + 5 : ℕ) : ℝ) ^ 2 ≤ 1 / ((n : ℝ) + 4) - 1 / (((n + 1 : ℕ) : ℝ) + 4) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at h ⊢
    linarith

lemma sum_inv_sq_le (D : ℕ) : ∑ d ∈ Icc 5 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 4 := by
  have hsub : Icc 5 D ⊆ Ico 5 (D + 5) := by
    intro d hd; simp only [Finset.mem_Icc, Finset.mem_Ico] at hd ⊢; omega
  calc ∑ d ∈ Icc 5 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ ∑ d ∈ Ico 5 (D + 5), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / 4 - 1 / ((D : ℝ) + 4) := tele D
    _ ≤ 1 / 4 := by have : (0 : ℝ) < 1 / ((D : ℝ) + 4) := by positivity
                    linarith

/-- number of primes `≤ D` is at most `D / 3 + 3` (for `D ≥ 6`) -/
lemma card_primes_le (D : ℕ) (hD : 6 ≤ D) :
    (#{p ∈ range (D + 1) | p.Prime} : ℝ) ≤ (D : ℝ) / 3 + 3 := by
  have h1 : #{p ∈ range (D + 1) | p.Prime} = Nat.primeCounting' (D + 1) := by
    rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h2 := Nat.primeCounting'_add_le (a := 6) (k := 7) (by norm_num) (by norm_num) (D - 6)
  have h3 : Nat.primeCounting' 7 = 3 := by decide
  have h4 : Nat.totient 6 = 2 := by decide
  rw [show 7 + (D - 6) = D + 1 by omega, h3, h4] at h2
  rw [h1]
  have h5 : ((D - 6) / 6 : ℕ) * 6 ≤ D - 6 := Nat.div_mul_le_self _ _
  have h6 : (Nat.primeCounting' (D + 1) : ℝ) ≤ 3 + 2 * (((D - 6) / 6 : ℕ) + 1 : ℝ) := by
    exact_mod_cast h2
  have h7 : (((D - 6) / 6 : ℕ) : ℝ) * 6 ≤ (D : ℝ) - 6 := by
    have : (((D - 6) / 6 : ℕ) * 6 : ℕ) ≤ D - 6 := h5
    have h8 : ((D - 6 : ℕ) : ℝ) = (D : ℝ) - 6 := by push_cast [Nat.cast_sub hD]; ring
    rw [← h8]; exact_mod_cast this
  linarith

/-- The squarefree gap `√x`: for `x ≥ 4000` there is a squarefree `y ∈ (x, x + √x]`. -/
theorem exists_squarefree_sqrt (x : ℕ) (hx : 4000 ≤ x) :
    ∃ y, x < y ∧ y ≤ x + Nat.sqrt x ∧ Squarefree y := by
  set L := Nat.sqrt x with hL
  set D := Nat.sqrt (x + L) with hDdef
  have hL61 : 61 ≤ L := by
    rw [hL]; exact Nat.le_sqrt'.mpr (by omega)
  have hxL : x < (L + 1) ^ 2 := by rw [hL]; exact Nat.lt_succ_sqrt' x
  have hDL : D ≤ L + 1 := by
    rw [hDdef]
    have : x + L < (L + 2) ^ 2 := by nlinarith
    have := Nat.sqrt_lt'.mpr this
    omega
  have hD6 : 6 ≤ D := by
    rw [hDdef]; exact Nat.le_sqrt'.mpr (by nlinarith)
  by_contra hno
  push Not at hno
  -- every element of the interval is divisible by `p²` for a prime `p ≤ D`
  set S := {p ∈ range (D + 1) | p.Prime} with hS
  have hcover : Ioc x (x + L) ⊆ S.biUnion (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n}) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hns : ¬ Squarefree n := hno n hn'.1 hn'.2
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpn⟩ := hns
    have hpp : p.Prime := hp
    have hple : p * p ≤ n := Nat.le_of_dvd (by omega) hpn
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpp⟩
      have : p ≤ D := by rw [hDdef]; exact Nat.le_sqrt.mpr (by omega)
      omega
    · rw [Finset.mem_filter]; exact ⟨hn, by rw [pow_two]; exact hpn⟩
  have hcardL : #(Ioc x (x + L)) = L := by simp
  have hle1 : L ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
    calc L = #(Ioc x (x + L)) := hcardL.symm
      _ ≤ #(S.biUnion (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n})) := card_le_card hcover
      _ ≤ ∑ p ∈ S, #{n ∈ Ioc x (x + L) | p ^ 2 ∣ n} := card_biUnion_le
      _ ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          exact card_mult_le x L (p ^ 2) (by have := hpp.pos; positivity)
  -- real bound
  have hle2 : (L : ℝ) ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
    have : (L : ℝ) ≤ ((∑ p ∈ S, (L / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hle1
    rw [Nat.cast_sum] at this
    calc (L : ℝ) ≤ ∑ p ∈ S, (((L / p ^ 2 + 1 : ℕ)) : ℝ) := this
      _ ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          push_cast
          have := Nat.cast_div_le (α := ℝ) (m := L) (n := p ^ 2)
          push_cast at this
          linarith
      _ = ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
          rw [Finset.sum_add_distrib]; simp
  have hsub : S ⊆ {2, 3} ∪ Icc 5 D := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_range] at hp
    have h2 := hp.2.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp.2 (by decide)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hsum : ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) ≤ (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
    calc ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2)
        ≤ ∑ p ∈ ({2, 3} ∪ Icc 5 D : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) +
            ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) := by
            apply Finset.sum_union; rw [Finset.disjoint_left]; intro a ha hb
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha hb; omega
      _ ≤ (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
          have e1 : ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) = (L : ℝ) / 4 + (L : ℝ) / 9 := by
            rw [Finset.sum_pair (by norm_num)]; norm_num
          have e2 : ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) ≤ (L : ℝ) / 4 := by
            have := sum_inv_sq_le D
            have hL0 : (0 : ℝ) ≤ L := by positivity
            calc ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) = (L : ℝ) * ∑ p ∈ Icc 5 D, (1 : ℝ) / (p : ℝ) ^ 2 := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
              _ ≤ (L : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left this hL0
              _ = (L : ℝ) / 4 := by ring
          linarith
  have hS3 := card_primes_le D hD6
  have hDLr : (D : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hDL
  have hL61r : (61 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL61
  linarith


/-- The exponents `k ≤ 2`, from the gap `√x`. -/
theorem k_le_two : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x := by
  intro k hk1 hk2
  refine ⟨4000, fun x hx => ?_⟩
  obtain ⟨y, hxy, hyL, hy⟩ := exists_squarefree_sqrt x hx
  refine ⟨y, hxy, hy, ?_⟩
  have h1 : 1 ≤ y - x := by omega
  have h2 : y - x ≤ Nat.sqrt x := by omega
  calc (y - x) ^ k ≤ (y - x) ^ 2 := Nat.pow_le_pow_right h1 hk2
    _ ≤ Nat.sqrt x ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ x := Nat.sqrt_le' x

/-- Main: the cases `k ≤ 2` are proved, `3 ≤ k ≤ 4` is `H1`, `k ≥ 5` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1.H2 := by
  intro h1 h2 k hk
  rcases (show k ≤ 2 ∨ (3 ≤ k ∧ k ≤ 4) ∨ 5 ≤ k by omega) with h | ⟨h3, h4⟩ | h5
  · exact k_le_two k hk h
  · exact h1 k h3 h4
  · exact h2 k h5

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2
