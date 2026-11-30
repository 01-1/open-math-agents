import OMAStatements.S_oeis_a379298
import Mathlib

/-!
# High digit sums of even-length squares

An explicit family of squares removes all but the small decimal complements
from the comparison in A379298. At each root length we also compare a short
square with the square of its reflection about half a power of ten.

Write `s` for the decimal digit sum. With `T = 10^m`, the two families have
roots `6*T^2 - (5*T+1)/3` and `60*T^2 - (5*T+1)/3`. Extending the runs
in each root by one digit inserts two nines, a seven, and an eight into its
square. Thus the digit sum increases by 33. The small initial cases have
individual witnesses.

If a short square beats the benchmark, its complement in a string of
`2*n-1` nines has small digit sum. The proof also rules out complements of
digit sum below five at every width of at least three. The last three digits
and reduction modulo nine leave only the complement 110. The resulting
equation `x^2 + 111 = 10^l` fails modulo 41 or 271.

The theorem `small_width` settles the full comparison through nine root
digits. A root ending in zero reduces to the preceding width. The two
remaining cases distinguish roots coprime to ten from roots with a nonzero
last digit divisible by two or five.
-/

namespace OMA.R_oeis_a379298_R2

open OMA.S_oeis_a379298

/-- Residual short squares whose roots are units modulo ten. -/
def H1 : Prop := ∀ j k : ℕ, 9 ≤ j → k.Coprime 10 →
    10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
    5 ≤ digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) →
    digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) < 3 * (j / 2) + (if j % 2 = 0 then 2 else 11) →
    digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)

/-- Residual short squares whose roots end in 2, 4, 5, 6, or 8. -/
def H2 : Prop := ∀ j k : ℕ, 9 ≤ j → ¬ k.Coprime 10 → ¬ 10 ∣ k →
    10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
    5 ≤ digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) →
    digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) < 3 * (j / 2) + (if j % 2 = 0 then 2 else 11) →
    digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)

lemma repeat_value (t d : ℕ) :
    Nat.ofDigits 10 (List.replicate t d) = d * Nat.ofDigits 10 (List.replicate t 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih]
    ring

lemma power_from_ones (t : ℕ) :
    10 ^ t = 9 * Nat.ofDigits 10 (List.replicate t 1) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    ring

lemma odd_benchmark (m : ℕ) : ∃ y : ℕ,
    (Nat.digits 10 (y ^ 2)).length = 2 * (2 * m + 1) ∧ digitSum (y ^ 2) = 33 * m + 7 := by
  rcases m with _ | m
  · exact ⟨4, by decide, by decide⟩
  rcases m with _ | t
  · exact ⟨583, by decide, by decide⟩
  let root : List ℕ := [3, 3] ++ List.replicate t 3 ++ [8, 9] ++ List.replicate t 9 ++ [5]
  let square : List ℕ :=
    [9, 8] ++ List.replicate t 8 ++ [8, 7] ++ List.replicate t 7 ++
    [8, 9] ++ List.replicate t 9 ++ [9, 7] ++ List.replicate t 9 ++ [5, 3]
  have hsq : Nat.ofDigits 10 root ^ 2 = Nat.ofDigits 10 square := by
    simp only [root, square, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate, pow_add,
      pow_succ, pow_zero,
      repeat_value t 3, repeat_value t 7, repeat_value t 8, repeat_value t 9,
      power_from_ones t]
    ring
  have hd : Nat.digits 10 (Nat.ofDigits 10 square) = square := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [square, List.mem_replicate] at hd
      omega
    · intro h
      simp [square]
  refine ⟨Nat.ofDigits 10 root, ?_, ?_⟩
  · rw [hsq, hd]
    simp [square]
    omega
  · rw [digitSum, hsq, hd]
    simp [square, List.sum_replicate]
    omega

lemma even_benchmark (m : ℕ) : ∃ y : ℕ,
    (Nat.digits 10 (y ^ 2)).length = 2 * (2 * m + 2) ∧ digitSum (y ^ 2) = 33 * m + 16 := by
  rcases m with _ | m
  · exact ⟨41, by decide, by decide⟩
  rcases m with _ | m
  · exact ⟨5983, by decide, by decide⟩
  rcases m with _ | t
  · exact ⟨599833, by decide, by decide⟩
  let root : List ℕ :=
    [3, 3, 3] ++ List.replicate t 3 ++ [8, 9, 9, 9] ++ List.replicate t 9 ++ [5]
  let square : List ℕ :=
    [9, 8, 8] ++ List.replicate t 8 ++ [8, 7, 7] ++ List.replicate t 7 ++
    [2, 6, 9] ++ List.replicate t 9 ++ [9, 9, 7] ++ List.replicate t 9 ++ [9, 9, 5, 3]
  have hsq : Nat.ofDigits 10 root ^ 2 = Nat.ofDigits 10 square := by
    simp only [root, square, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate, pow_add,
      pow_succ, pow_zero,
      repeat_value t 3, repeat_value t 7, repeat_value t 8, repeat_value t 9,
      power_from_ones t]
    ring
  have hd : Nat.digits 10 (Nat.ofDigits 10 square) = square := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [square, List.mem_replicate] at hd
      omega
    · intro h
      simp [square]
  refine ⟨Nat.ofDigits 10 root, ?_, ?_⟩
  · rw [hsq, hd]
    simp [square]
    omega
  · rw [digitSum, hsq, hd]
    simp [square, List.sum_replicate]
    omega

lemma digit_step (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  by_cases h : x = 0
  · simp [h, digitSum]
  · change (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

/-- Subtracting from a full string of nines complements each digit, including leading zeros. -/
lemma complement_sum (l x : ℕ) (hx : x < 10 ^ l) :
    digitSum (10 ^ l - 1 - x) + digitSum x = 9 * l := by
  induction l generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, digitSum]
  | succ l ih =>
    rw [pow_succ] at hx ⊢
    have hq : x / 10 < 10 ^ l := by omega
    have h := ih (x / 10) hq
    have hr := Nat.mod_lt x (by decide : 0 < 10)
    have hsplit : 10 ^ l * 10 - 1 - x = 10 * (10 ^ l - 1 - x / 10) + (9 - x % 10) := by omega
    rw [digit_step (10 ^ l * 10 - 1 - x), digit_step x, hsplit]
    have hm : (10 * (10 ^ l - 1 - x / 10) + (9 - x % 10)) % 10 = 9 - x % 10 := by omega
    have hd : (10 * (10 ^ l - 1 - x / 10) + (9 - x % 10)) / 10 = 10 ^ l - 1 - x / 10 := by omega
    rw [hm, hd]
    omega

lemma digit_sum_zero (w : ℕ) (h : digitSum w = 0) : w = 0 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_contra hn
    have eq := digit_step w
    have hq : w / 10 = 0 := ih (w / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

set_option maxRecDepth 4096 in
/-- No power of ten is 111 more than a square. The two moduli have period five. -/
lemma not_power_gap (l x : ℕ) : x ^ 2 + 111 ≠ 10 ^ l := by
  intro h
  have period (p : ℕ) (hp : 10 ^ 5 ≡ 1 [MOD p]) : 10 ^ l ≡ 10 ^ (l % 5) [MOD p] := by
    calc
      10 ^ l = 10 ^ (l % 5) * (10 ^ 5) ^ (l / 5) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 10 ^ (l % 5) * 1 ^ (l / 5) [MOD p] := (Nat.ModEq.refl _).mul (hp.pow _)
      _ = _ := by simp
  have residues (p : ℕ) (hp : 10 ^ 5 ≡ 1 [MOD p]) :
      (x % p) ^ 2 + 111 ≡ 10 ^ (l % 5) [MOD p] := by
    calc
      (x % p) ^ 2 + 111 ≡ x ^ 2 + 111 [MOD p] :=
        ((Nat.mod_modEq x p).pow 2).add (Nat.ModEq.refl _)
      _ = 10 ^ l := h
      _ ≡ _ [MOD p] := period p hp
  by_cases four : l % 5 = 4
  · have table : ∀ i : Fin 271, ¬ (i.val ^ 2 + 111 ≡ 10 ^ 4 [MOD 271]) := by decide
    exact table ⟨x % 271, Nat.mod_lt _ (by decide)⟩ (four ▸ residues 271 (by decide))
  · have table : ∀ e : Fin 5, e.val ≠ 4 → ∀ i : Fin 41,
        ¬ (i.val ^ 2 + 111 ≡ 10 ^ e.val [MOD 41]) := by decide
    exact table ⟨l % 5, Nat.mod_lt _ (by decide)⟩ four
      ⟨x % 41, Nat.mod_lt _ (by decide)⟩ (residues 41 (by decide))

/-- A square below a power of ten of exponent at least three misses at least
five from the all-nines digit sum, even if its expansion is padded with zeros. -/
lemma square_deficit (l x : ℕ) (hl : 3 ≤ l) (hx : x ^ 2 < 10 ^ l) :
    5 ≤ digitSum (10 ^ l - 1 - x ^ 2) := by
  let w := 10 ^ l - 1 - x ^ 2
  change 5 ≤ digitSum w
  by_contra! small
  have split : x ^ 2 + w + 1 = 10 ^ l := by dsimp [w]; omega
  have h9 : 10 ^ l ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow l
  have reduced : (x % 9) ^ 2 + digitSum w ≡ x ^ 2 + w [MOD 9] :=
    ((Nat.mod_modEq x 9).pow 2).add (Nat.modEq_nine_digits_sum w).symm
  have zero9 : ((x % 9) ^ 2 + digitSum w) % 9 = 0 := by
    change _ % 9 = _ % 9 at reduced h9
    omega
  have table9 : ∀ i : Fin 9, ∀ d : Fin 5,
      (i.val ^ 2 + d.val) % 9 = 0 → d.val ≤ 2 := by decide
  have two := table9 ⟨x % 9, Nat.mod_lt _ (by decide)⟩ ⟨digitSum w, small⟩ zero9
  change digitSum w ≤ 2 at two
  let a := w % 10
  let b := w / 10 % 10
  let c := w / 100 % 10
  have parts : digitSum w = a + b + c + digitSum (w / 1000) := by
    have h0 := digit_step w
    have h1 := digit_step (w / 10)
    have h2 := digit_step (w / 100)
    norm_num [Nat.div_div_eq_div_mul] at h0 h1 h2
    dsimp [a, b, c]
    omega
  have h40 : 40 ∣ 10 ^ l :=
    dvd_trans (by decide : 40 ∣ (10 : ℕ) ^ 3) (pow_dvd_pow 10 hl)
  have factor : (x % 40) ^ 2 + w + 1 ≡ x ^ 2 + w + 1 [MOD 40] :=
    (((Nat.mod_modEq x 40).pow 2).add (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)
  have zero40 : ((x % 40) ^ 2 + a + 10 * b + 100 * c + 1) % 40 = 0 := by
    change _ % 40 = _ % 40 at factor
    have h := Nat.mod_eq_zero_of_dvd h40
    dsimp [a, b, c]
    omega
  have table40 : ∀ i : Fin 40, ∀ A B C : Fin 3,
      A.val + B.val + C.val ≤ 2 →
      (i.val ^ 2 + A.val + 10 * B.val + 100 * C.val + 1) % 40 = 0 →
      A.val = 0 ∧ B.val = 1 ∧ C.val = 1 := by decide
  have budget : a + b + c ≤ 2 := by omega
  have digits := table40 ⟨x % 40, Nat.mod_lt _ (by decide)⟩
    ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ budget zero40
  obtain ⟨ha, hb, hc⟩ := digits
  change a = 0 at ha
  change b = 1 at hb
  change c = 1 at hc
  have hq := digit_sum_zero (w / 1000) (by omega)
  have hw : w = 110 := by dsimp [a, b, c] at ha hb hc; omega
  exact not_power_gap l x (by omega)

lemma length_at (l z : ℕ) :
    (Nat.digits 10 z).length = l + 1 ↔ 10 ^ l ≤ z ∧ z < 10 ^ (l + 1) := by
  have low := Nat.lt_digits_length_iff (k := l) (by decide : 1 < 10) z
  have high := Nat.digits_length_le_iff (k := l + 1) (by decide : 1 < 10) z
  omega

lemma roots_iff_length (l k : ℕ) :
    k ∈ nDigitSquareRoots l ↔ (Nat.digits 10 (k ^ 2)).length = l := by
  simp only [nDigitSquareRoots, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hbound := Nat.lt_base_pow_length_digits (b := 10) (m := k ^ 2) (by decide)
  rw [h] at hbound
  exact lt_of_le_of_lt (by nlinarith [Nat.le_mul_self k]) hbound

lemma long_bounds (j k : ℕ) :
    k ∈ nDigitSquareRoots (2 * (j + 1)) ↔
      10 * (10 ^ j) ^ 2 ≤ k ^ 2 ∧ k ^ 2 < (10 * 10 ^ j) ^ 2 := by
  rw [roots_iff_length, show 2 * (j + 1) = j * 2 + 1 + 1 by omega, length_at]
  rw [pow_succ (10 : ℕ) (j * 2 + 1), pow_succ (10 : ℕ) (j * 2), pow_mul]
  ring_nf

lemma long_subset (j : ℕ) :
    nDigitSquareRoots (2 * (j + 1)) ⊆ nDigitNumbers (j + 1) := by
  intro k hk
  obtain ⟨hl, hu⟩ := (long_bounds j k).1 hk
  change k ∈ Finset.Ico (10 ^ (j + 1 - 1)) (10 ^ (j + 1))
  rw [Finset.mem_Ico, Nat.add_sub_cancel, pow_succ]
  constructor
  · by_contra! ht
    have hs := Nat.pow_le_pow_left ht.le 2
    have hp : 0 < 10 ^ j := by positivity
    nlinarith
  · by_contra! ht
    have hs := Nat.pow_le_pow_left ht 2
    nlinarith

lemma short_bounds (j k : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) :
    10 ^ j ≤ k ∧ k ^ 2 < 10 * (10 ^ j) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  simp only [Nat.add_sub_cancel, pow_succ] at hlo hhi
  have hup : k ^ 2 < (10 * 10 ^ j) ^ 2 := by
    apply Nat.pow_lt_pow_left _ (by decide)
    simpa [Nat.mul_comm] using hhi
  exact ⟨hlo, lt_of_not_ge fun h => hs ((long_bounds j k).2 ⟨h, hup⟩)⟩

lemma reflected_long (j k : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) :
    10 ^ (j + 1) - k ∈ nDigitSquareRoots (2 * (j + 1)) := by
  obtain ⟨hlo, hsq⟩ := short_bounds j k hk hs
  have hp : 0 < 10 ^ j := by positivity
  have h4 : k < 4 * 10 ^ j := by
    by_contra! ht
    have hh := Nat.pow_le_pow_left ht 2
    nlinarith
  rw [long_bounds, pow_succ (10 : ℕ) j]
  have h6 : 6 * 10 ^ j ≤ 10 ^ j * 10 - k := by omega
  have hu : 10 ^ j * 10 - k < 10 * 10 ^ j := by omega
  refine ⟨?_, Nat.pow_lt_pow_left hu (by decide)⟩
  have hh := Nat.pow_le_pow_left h6 2
  nlinarith

/-- Among ties a long-square root is larger than every short-square root. -/
lemma short_lt_long (j k y : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) (hy : y ∈ nDigitSquareRoots (2 * (j + 1))) :
    k < y := by
  have hshort := (short_bounds j k hk hs).2
  have hlong := ((long_bounds j y).1 hy).1
  by_contra! ht
  have hh := Nat.pow_le_pow_left ht 2
  omega

lemma compare_maximizers (j : ℕ)
    (cover : ∀ k ∈ nDigitNumbers (j + 1), ∃ y ∈ nDigitSquareRoots (2 * (j + 1)),
      digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  have hsub := long_subset j
  have heq : maxSqDigitSum (2 * (j + 1)) = maxDigitSumOfSq (j + 1) := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => Finset.le_sup (f := fun x => digitSum (x ^ 2)) (hsub hk)
    · apply Finset.sup_le
      intro k hk
      obtain ⟨y, hy, hd⟩ := cover k hk
      exact hd.trans (Finset.le_sup (f := fun x => digitSum (x ^ 2)) hy)
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hmem, hscore⟩ := Finset.mem_filter.mp hk
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hsub hmem, hscore.trans heq⟩)
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hmem, hscore⟩ := Finset.mem_filter.mp hk
    by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hlong, hscore.trans heq.symm⟩)
    · obtain ⟨y, hy, hd⟩ := cover k hmem
      have hys : digitSum (y ^ 2) = maxSqDigitSum (2 * (j + 1)) := by
        apply le_antisymm (Finset.le_sup (f := fun x => digitSum (x ^ 2)) hy)
        calc
          maxSqDigitSum _ = maxDigitSumOfSq _ := heq
          _ = digitSum (k ^ 2) := hscore.symm
          _ ≤ digitSum (y ^ 2) := hd
      exact (short_lt_long j k y hmem hlong hy).le.trans
        (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hy, hys⟩))

/-- Up to nine root digits, a single certified long square reaches the universal
upper bound for short squares, or exceeds it. -/
lemma small_width (j : ℕ) (hj : j < 9) : a (2 * (j + 1)) = b (j + 1) := by
  have witness : ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧
      9 * (2 * j + 1) - (if j = 0 then 0 else 5) ≤ digitSum (y ^ 2) := by
    interval_cases j
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨83, by decide, by decide⟩
    · exact ⟨937, by decide, by decide⟩
    · exact ⟨9417, by decide, by decide⟩
    · exact ⟨94863, by decide, by decide⟩
    · exact ⟨987917, by decide, by decide⟩
    · exact ⟨9893887, by decide, by decide⟩
    · exact ⟨99483667, by decide, by decide⟩
    · exact ⟨994927133, by decide, by decide⟩
  obtain ⟨y, hy, bound⟩ := witness
  apply compare_maximizers j
  intro k hk
  by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
  · exact ⟨k, hlong, le_rfl⟩
  have hshort := (short_bounds j k hk hlong).2
  have cut : (10 : ℕ) ^ (2 * j + 1) = 10 * (10 ^ j) ^ 2 := by
    rw [show 2 * j = j * 2 by omega, pow_succ, pow_mul]
    ring
  rw [← cut] at hshort
  have hd := complement_sum _ _ hshort
  refine ⟨y, (roots_iff_length _ _).2 hy, ?_⟩
  by_cases h0 : j = 0
  · simp only [if_pos h0, Nat.sub_zero] at bound
    omega
  · simp only [if_neg h0] at bound
    have := square_deficit _ _ (by omega : 3 ≤ 2 * j + 1) hshort
    omega

lemma sufficient_at (j B C : ℕ) (total : B + C = 9 * (2 * (j + 1) - 1))
    (benchmark : ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (y ^ 2) = B)
    (remaining : ∀ k : ℕ, 10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * (j + 1) - 1) →
      digitSum (10 ^ (2 * (j + 1) - 1) - 1 - k ^ 2) < C →
      digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  apply compare_maximizers j
  intro k hk
  by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
  · exact ⟨k, hlong, le_rfl⟩
  obtain ⟨hlo, hshort⟩ := short_bounds j k hk hlong
  have hcut : (10 : ℕ) ^ (2 * (j + 1) - 1) = 10 * (10 ^ j) ^ 2 := by
    rw [show 2 * (j + 1) - 1 = j * 2 + 1 by omega, pow_succ, pow_mul]
    ring
  rw [← hcut] at hshort
  by_cases hbench : digitSum (k ^ 2) ≤ B
  · obtain ⟨y, hy, hd⟩ := benchmark
    exact ⟨y, (roots_iff_length _ _).2 hy, hd ▸ hbench⟩
  by_cases href : digitSum (k ^ 2) ≤ digitSum ((10 ^ (j + 1) - k) ^ 2)
  · exact ⟨_, reflected_long j k hk hlong, href⟩
  have hcomp := complement_sum _ _ hshort
  obtain ⟨y, hy, hscore⟩ := remaining k hlo hshort (by omega) (by omega)
  exact ⟨y, (roots_iff_length _ _).2 hy, hscore⟩

lemma top_score_spec (s : Finset ℕ) (f : ℕ → ℕ) (hs : s.Nonempty) :
    let z := (s.filter (fun x => f x = s.sup f)).sup id
    z ∈ s ∧ f z = s.sup f := by
  obtain ⟨u, hu, hus⟩ := s.exists_mem_eq_sup hs f
  have hex : (s.filter (fun x => f x = s.sup f)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨hu, hus.symm⟩⟩
  obtain ⟨v, hv, hvs⟩ := Finset.exists_mem_eq_sup _ hex id
  dsimp only
  rw [hvs]
  exact Finset.mem_filter.mp hv

/-- Equality of the two maximizing roots gives a long witness for every short
square at that width. This also proves the necessity of both residual tests. -/
lemma necessary_at (n k : ℕ) (h : a (2 * n) = b n) (hl : 10 ^ (n - 1) ≤ k)
    (hs : k ^ 2 < 10 ^ (2 * n - 1)) (hex : (nDigitSquareRoots (2 * n)).Nonempty) :
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * n ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
  have hcut : (10 : ℕ) ^ (2 * n - 1) ≤ (10 ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm n 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : k ∈ nDigitNumbers n := by
    apply Finset.mem_Ico.mpr
    refine ⟨hl, ?_⟩
    by_contra! ht
    have hh := Nat.pow_le_pow_left ht 2
    omega
  have short := top_score_spec (nDigitNumbers n) (fun x => digitSum (x ^ 2)) ⟨k, hk⟩
  have long := top_score_spec (nDigitSquareRoots (2 * n)) (fun x => digitSum (x ^ 2)) hex
  change a (2 * n) ∈ nDigitSquareRoots (2 * n) ∧ _ at long
  have hb : digitSum ((b n) ^ 2) = maxDigitSumOfSq n := short.2
  refine ⟨a (2 * n), (roots_iff_length _ _).1 long.1, ?_⟩
  rw [h, hb]
  exact Finset.le_sup (f := fun x => digitSum (x ^ 2)) hk

lemma long_nonempty (j : ℕ) : (nDigitSquareRoots (2 * (j + 1))).Nonempty := by
  refine ⟨5 * 10 ^ j, (long_bounds j _).2 ⟨?_, ?_⟩⟩
  all_goals have hp : 0 < (10 ^ j : ℕ) ^ 2 := by positivity
  all_goals nlinarith

lemma residuals_necessary (h : ∀ n : ℕ, 1 ≤ n → a (2 * n) = b n) : H1 ∧ H2 := by
  have cover (j k : ℕ) (hl : 10 ^ j ≤ k) (hs : k ^ 2 < 10 ^ (2 * j + 1)) :
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
    exact necessary_at _ k (h (j + 1) (by omega)) (by simpa using hl)
      (by simpa only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hs) (long_nonempty j)
  exact ⟨fun j k _ _ hl hs _ _ _ => cover j k hl hs,
    fun j k _ _ _ hl hs _ _ _ => cover j k hl hs⟩

lemma shift_score (k : ℕ) : digitSum ((10 * k) ^ 2) = digitSum (k ^ 2) := by
  have shift (z : ℕ) : digitSum (10 * z) = digitSum z := by
    rw [digit_step (10 * z)]
    simp
  rw [show (10 * k) ^ 2 = 10 * (10 * k ^ 2) by ring, shift, shift]

/-- Strip one trailing zero and lift a witness back by multiplying it by ten. -/
lemma trailing_zero (j v : ℕ) (prev : a (2 * (j + 1)) = b (j + 1))
    (lo : 10 ^ (j + 1) ≤ 10 * v) (hs : (10 * v) ^ 2 < 10 ^ (2 * (j + 1) + 1)) :
    ∃ z : ℕ, (Nat.digits 10 (z ^ 2)).length = 2 * (j + 2) ∧
      digitSum ((10 * v) ^ 2) ≤ digitSum (z ^ 2) := by
  have hl : 10 ^ j ≤ v := by rw [pow_succ] at lo; omega
  have hp : v ^ 2 < 10 ^ (2 * (j + 1) - 1) := by
    rw [show 2 * (j + 1) + 1 = (2 * (j + 1) - 1) + 2 by omega, pow_add] at hs
    nlinarith only [hs]
  obtain ⟨y, hy, hscore⟩ := necessary_at _ v prev (by simpa using hl) hp (long_nonempty j)
  refine ⟨10 * y, ?_, by simpa only [shift_score] using hscore⟩
  have bounds := (long_bounds j y).1 ((roots_iff_length _ _).2 hy)
  apply (roots_iff_length _ _).1
  apply (long_bounds (j + 1) _).2
  rw [pow_succ (10 : ℕ) j]
  constructor <;> nlinarith only [bounds.1, bounds.2]

lemma remaining_at (unitCase : H1) (otherCase : H2) (j : ℕ) (large : 9 ≤ j)
    (zeroCase : ∀ k : ℕ, 10 ∣ k → 10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  have handle (k : ℕ) (lo : 10 ^ j ≤ k) (hs : k ^ 2 < 10 ^ (2 * (j + 1) - 1))
      (hd : digitSum (10 ^ (2 * (j + 1) - 1) - 1 - k ^ 2) <
        3 * (j / 2) + (if j % 2 = 0 then 2 else 11))
      (href : digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2)) :
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hd hs
    by_cases hz : 10 ∣ k
    · exact zeroCase k hz lo hs
    have hmin := square_deficit _ _ (by omega : 3 ≤ 2 * j + 1) hs
    by_cases hu : k.Coprime 10
    · exact unitCase j k large hu lo hs hmin hd href
    · exact otherCase j k large hu hz lo hs hmin hd href
  have parity : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
  obtain ⟨m, rfl | rfl⟩ := parity
  · apply sufficient_at (2 * m) (33 * m + 7) (3 * m + 2) (by omega) (odd_benchmark m)
    intro k hl hs hd hr
    exact handle k hl hs (by simpa [Nat.mul_comm 2 m] using hd) hr
  · apply sufficient_at (2 * m + 1) (33 * m + 16) (3 * m + 11) (by omega) (even_benchmark m)
    intro k hl hs hd hr
    exact handle k hl hs (by
      rw [if_neg (by omega : (2 * m + 1) % 2 ≠ 0), show (2 * m + 1) / 2 = m by omega]
      exact hd) hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379298.main := by
  intro units nonunits n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction j with
  | zero => exact small_width 0 (by decide)
  | succ j ih =>
    by_cases small : j + 1 < 9
    · exact small_width (j + 1) small
    apply remaining_at units nonunits (j + 1) (by omega)
    rintro k ⟨v, rfl⟩ lo hs
    exact trailing_zero j v ih lo hs

end OMA.R_oeis_a379298_R2
