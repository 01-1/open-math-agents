import OMAReductions.R_oeis_a004277_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a004277

namespace A004277Certificate

-- Verify that the two prime endpoints are consecutive using a proper
-- factor for each integer strictly between them.
private theorem certified_gap (p k : ℕ) (hs : 0 < k)
    (hp : p.Prime) (hq : (p + k).Prime) (factors : List ℕ)
    (cert : ∀ i : Fin (k - 1), let d := factors[i.val]?.getD 0
      1 < d ∧ d < p + 1 + i.val ∧ d ∣ p + 1 + i.val) :
    ∃ n : ℕ, primeGap n = k := by
  have hnop (m : ℕ) (hmp : p < m) (hmq : m < p + k) : ¬ m.Prime := by
    intro hm
    let i : Fin (k - 1) := ⟨m - (p + 1), by omega⟩
    have hval : p + 1 + i.val = m := by dsimp [i]; omega
    have hd := cert i
    dsimp only at hd
    rw [hval] at hd
    rcases (Nat.dvd_prime hm).mp hd.2.2 with h | h <;> omega
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := by
    apply hmono.lt_iff_lt.mp
    rw [hi, hj]
    omega
  have hsucc : j = i + 1 := by
    by_contra h
    have hleft := hmono (show i < i + 1 by omega)
    have hright := hmono (show i + 1 < j by omega)
    rw [hi] at hleft
    rw [hj] at hright
    exact hnop _ hleft hright (Nat.prime_nth_prime _)
  refine ⟨i, ?_⟩
  unfold primeGap
  rw [← hsucc, hi, hj]
  omega

set_option maxRecDepth 10000 in
private theorem gap2 : ∃ n : ℕ, primeGap n = 2 :=
  certified_gap 3 2 (by decide) (by norm_num) (by norm_num)
    [2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap4 : ∃ n : ℕ, primeGap n = 4 :=
  certified_gap 7 4 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap6 : ∃ n : ℕ, primeGap n = 6 :=
  certified_gap 23 6 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap8 : ∃ n : ℕ, primeGap n = 8 :=
  certified_gap 89 8 (by decide) (by norm_num) (by norm_num)
    [2, 7, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap10 : ∃ n : ℕ, primeGap n = 10 :=
  certified_gap 139 10 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap12 : ∃ n : ℕ, primeGap n = 12 :=
  certified_gap 199 12 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap14 : ∃ n : ℕ, primeGap n = 14 :=
  certified_gap 113 14 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap16 : ∃ n : ℕ, primeGap n = 16 :=
  certified_gap 1831 16 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap18 : ∃ n : ℕ, primeGap n = 18 :=
  certified_gap 523 18 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap20 : ∃ n : ℕ, primeGap n = 20 :=
  certified_gap 887 20 (by decide) (by norm_num) (by norm_num)
    [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap22 : ∃ n : ℕ, primeGap n = 22 :=
  certified_gap 1129 22 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3,
    2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap24 : ∃ n : ℕ, primeGap n = 24 :=
  certified_gap 1669 24 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3,
    2, 19, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap26 : ∃ n : ℕ, primeGap n = 26 :=
  certified_gap 2477 26 (by decide) (by norm_num) (by norm_num)
    [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11,
    2, 3, 2, 41, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap28 : ∃ n : ℕ, primeGap n = 28 :=
  certified_gap 2971 28 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3,
    2, 41, 2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap30 : ∃ n : ℕ, primeGap n = 30 :=
  certified_gap 4297 30 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3,
    2, 7, 2, 29, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap32 : ∃ n : ℕ, primeGap n = 32 :=
  certified_gap 5591 32 (by decide) (by norm_num) (by norm_num)
    [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31,
    2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap34 : ∃ n : ℕ, primeGap n = 34 :=
  certified_gap 1327 34 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3,
    2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap36 : ∃ n : ℕ, primeGap n = 36 :=
  certified_gap 9551 36 (by decide) (by norm_num) (by norm_num)
    [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17,
    2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap38 : ∃ n : ℕ, primeGap n = 38 :=
  certified_gap 30593 38 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 37, 2, 71, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11,
    2, 3, 2, 17, 2, 67, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap40 : ∃ n : ℕ, primeGap n = 40 :=
  certified_gap 19333 40 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 61, 2, 83, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3,
    2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap42 : ∃ n : ℕ, primeGap n = 42 :=
  certified_gap 16141 42 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3,
    2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11,
    2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap44 : ∃ n : ℕ, primeGap n = 44 :=
  certified_gap 15683 44 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41,
    2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3,
    2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap46 : ∃ n : ℕ, primeGap n = 46 :=
  certified_gap 81463 46 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 41, 2, 257, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 17, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 19, 2, 227, 2, 3, 2, 13, 2, 11, 2, 3, 2, 149,
    2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap48 : ∃ n : ℕ, primeGap n = 48 :=
  certified_gap 28229 48 (by decide) (by norm_num) (by norm_num)
    [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 61, 2, 3, 2, 47, 2, 13,
    2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 23, 2, 3,
    2, 17, 2, 7, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap50 : ∃ n : ℕ, primeGap n = 50 :=
  certified_gap 31907 50 (by decide) (by norm_num) (by norm_num)
    [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7,
    2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3,
    2, 43, 2, 89, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap52 : ∃ n : ℕ, primeGap n = 52 :=
  certified_gap 19609 52 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3,
    2, 67, 2, 29, 2, 3, 2, 73, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7,
    2, 43, 2, 3, 2, 5, 2, 11, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap54 : ∃ n : ℕ, primeGap n = 54 :=
  certified_gap 35617 54 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 179, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3,
    2, 157, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 101, 2, 3, 2, 181,
    2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap56 : ∃ n : ℕ, primeGap n = 56 :=
  certified_gap 82073 56 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 211, 2, 79, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 11,
    2, 3, 2, 53, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 157, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 17, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap58 : ∃ n : ℕ, primeGap n = 58 :=
  certified_gap 44293 58 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43,
    2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap60 : ∃ n : ℕ, primeGap n = 60 :=
  certified_gap 43331 60 (by decide) (by norm_num) (by norm_num)
    [2, 17, 2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7,
    2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3,
    2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap62 : ∃ n : ℕ, primeGap n = 62 :=
  certified_gap 34061 62 (by decide) (by norm_num) (by norm_num)
    [2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 173,
    2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3,
    2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149,
    2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap64 : ∃ n : ℕ, primeGap n = 64 :=
  certified_gap 89689 64 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 257, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 109, 2, 3,
    2, 283, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 53,
    2, 61, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 11,
    2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap66 : ∃ n : ℕ, primeGap n = 66 :=
  certified_gap 162143 66 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 31, 2, 17,
    2, 3, 2, 257, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 127, 2, 157, 2, 3,
    2, 5, 2, 79, 2, 3, 2, 59, 2, 241, 2, 3, 2, 7, 2, 61, 2, 3, 2, 19,
    2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap68 : ∃ n : ℕ, primeGap n = 68 :=
  certified_gap 134513 68 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 7,
    2, 3, 2, 13, 2, 19, 2, 3, 2, 83, 2, 5, 2, 3, 2, 157, 2, 197, 2, 3,
    2, 5, 2, 239, 2, 3, 2, 7, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2, 23,
    2, 5, 2, 3, 2, 59, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap70 : ∃ n : ℕ, primeGap n = 70 :=
  certified_gap 173359 70 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 281, 2, 3,
    2, 13, 2, 7, 2, 3, 2, 83, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 317,
    2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 37,
    2, 3, 2, 61, 2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap72 : ∃ n : ℕ, primeGap n = 72 :=
  certified_gap 31397 72 (by decide) (by norm_num) (by norm_num)
    [2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89,
    2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3,
    2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83,
    2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap74 : ∃ n : ℕ, primeGap n = 74 :=
  certified_gap 404597 74 (by decide) (by norm_num) (by norm_num)
    [2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 401, 2, 311, 2, 3, 2, 5, 2, 17,
    2, 3, 2, 7, 2, 47, 2, 3, 2, 239, 2, 41, 2, 3, 2, 293, 2, 5, 2, 3,
    2, 23, 2, 167, 2, 3, 2, 5, 2, 173, 2, 3, 2, 13, 2, 113, 2, 3, 2, 11,
    2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap76 : ∃ n : ℕ, primeGap n = 76 :=
  certified_gap 212701 76 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 37, 2, 3, 2, 281, 2, 13, 2, 3,
    2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 229,
    2, 19, 2, 3, 2, 79, 2, 41, 2, 3, 2, 31, 2, 5, 2, 3, 2, 151, 2, 137,
    2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 11, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap78 : ∃ n : ℕ, primeGap n = 78 :=
  certified_gap 188029 78 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 59, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3,
    2, 173, 2, 383, 2, 3, 2, 89, 2, 181, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7,
    2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 7, 2, 3, 2, 127, 2, 11,
    2, 3, 2, 239, 2, 5, 2, 3, 2, 79, 2, 137, 2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap80 : ∃ n : ℕ, primeGap n = 80 :=
  certified_gap 542603 80 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 73, 2, 281, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 17,
    2, 3, 2, 163, 2, 431, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 79, 2, 71, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11,
    2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 29, 2, 3, 2, 661, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap82 : ∃ n : ℕ, primeGap n = 82 :=
  certified_gap 265621 82 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 23, 2, 3, 2, 491, 2, 109, 2, 3, 2, 103, 2, 11, 2, 3,
    2, 7, 2, 5, 2, 3, 2, 211, 2, 421, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11,
    2, 113, 2, 3, 2, 149, 2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 379, 2, 13,
    2, 3, 2, 5, 2, 389, 2, 3, 2, 47, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3,
    2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap84 : ∃ n : ℕ, primeGap n = 84 :=
  certified_gap 461717 84 (by decide) (by norm_num) (by norm_num)
    [2, 19, 2, 3, 2, 37, 2, 5, 2, 3, 2, 83, 2, 181, 2, 3, 2, 5, 2, 17,
    2, 3, 2, 7, 2, 389, 2, 3, 2, 11, 2, 103, 2, 3, 2, 557, 2, 5, 2, 3,
    2, 277, 2, 409, 2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 13, 2, 3, 2, 43,
    2, 163, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 11, 2, 3, 2, 5, 2, 7,
    2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap86 : ∃ n : ℕ, primeGap n = 86 :=
  certified_gap 155921 86 (by decide) (by norm_num) (by norm_num)
    [2, 41, 2, 3, 2, 241, 2, 211, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17,
    2, 3, 2, 5, 2, 11, 2, 3, 2, 277, 2, 7, 2, 3, 2, 83, 2, 263, 2, 3,
    2, 23, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7,
    2, 151, 2, 3, 2, 13, 2, 389, 2, 3, 2, 47, 2, 5, 2, 3, 2, 257, 2, 73,
    2, 3, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap88 : ∃ n : ℕ, primeGap n = 88 :=
  certified_gap 544279 88 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 719, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3,
    2, 29, 2, 61, 2, 3, 2, 37, 2, 107, 2, 3, 2, 7, 2, 5, 2, 3, 2, 157,
    2, 113, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 229, 2, 3, 2, 43, 2, 179,
    2, 3, 2, 223, 2, 5, 2, 3, 2, 13, 2, 683, 2, 3, 2, 5, 2, 11, 2, 3,
    2, 73, 2, 53, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap90 : ∃ n : ℕ, primeGap n = 90 :=
  certified_gap 404851 90 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 5, 2, 61, 2, 3, 2, 89, 2, 251, 2, 3, 2, 53, 2, 23, 2, 3,
    2, 7, 2, 5, 2, 3, 2, 113, 2, 67, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31,
    2, 103, 2, 3, 2, 181, 2, 11, 2, 3, 2, 157, 2, 5, 2, 3, 2, 19, 2, 13,
    2, 3, 2, 5, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 29, 2, 7, 2, 3,
    2, 307, 2, 5, 2, 3, 2, 557, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap92 : ∃ n : ℕ, primeGap n = 92 :=
  certified_gap 927869 92 (by decide) (by norm_num) (by norm_num)
    [2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 619, 2, 11, 2, 3, 2, 101, 2, 23,
    2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 509, 2, 3,
    2, 17, 2, 7, 2, 3, 2, 109, 2, 433, 2, 3, 2, 31, 2, 5, 2, 3, 2, 467,
    2, 293, 2, 3, 2, 5, 2, 199, 2, 3, 2, 7, 2, 431, 2, 3, 2, 251, 2, 11,
    2, 3, 2, 13, 2, 5, 2, 3, 2, 163, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap94 : ∃ n : ℕ, primeGap n = 94 :=
  certified_gap 1100977 94 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3,
    2, 59, 2, 11, 2, 3, 2, 5, 2, 353, 2, 3, 2, 67, 2, 787, 2, 3, 2, 269,
    2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 179, 2, 19, 2, 3, 2, 5, 2, 7,
    2, 3, 2, 157, 2, 29, 2, 3, 2, 97, 2, 809, 2, 3, 2, 359, 2, 5, 2, 3,
    2, 73, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap96 : ∃ n : ℕ, primeGap n = 96 :=
  certified_gap 360653 96 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2, 101, 2, 29,
    2, 3, 2, 19, 2, 11, 2, 3, 2, 293, 2, 5, 2, 3, 2, 7, 2, 373, 2, 3,
    2, 5, 2, 107, 2, 3, 2, 11, 2, 7, 2, 3, 2, 197, 2, 23, 2, 3, 2, 37,
    2, 5, 2, 3, 2, 163, 2, 137, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 181,
    2, 3, 2, 13, 2, 151, 2, 3, 2, 97, 2, 5, 2, 3, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap98 : ∃ n : ℕ, primeGap n = 98 :=
  certified_gap 604073 98 (by decide) (by norm_num) (by norm_num)
    [2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 11, 2, 3, 2, 47, 2, 7,
    2, 3, 2, 13, 2, 29, 2, 3, 2, 503, 2, 5, 2, 3, 2, 11, 2, 263, 2, 3,
    2, 5, 2, 389, 2, 3, 2, 7, 2, 13, 2, 3, 2, 347, 2, 17, 2, 3, 2, 191,
    2, 5, 2, 3, 2, 67, 2, 23, 2, 3, 2, 5, 2, 53, 2, 3, 2, 151, 2, 11,
    2, 3, 2, 29, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 233, 2] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem gap100 : ∃ n : ℕ, primeGap n = 100 :=
  certified_gap 396733 100 (by decide) (by norm_num) (by norm_num)
    [2, 3, 2, 11, 2, 7, 2, 3, 2, 113, 2, 5, 2, 3, 2, 29, 2, 37, 2, 3,
    2, 5, 2, 41, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 31, 2, 3, 2, 13,
    2, 5, 2, 3, 2, 619, 2, 7, 2, 3, 2, 5, 2, 149, 2, 3, 2, 463, 2, 419,
    2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3,
    2, 5, 2, 79, 2, 3, 2, 47, 2, 7, 2, 3, 2, 97, 2, 101, 2, 3, 2] (by decide +kernel)

end A004277Certificate

theorem OMA.solution : OMA.R_oeis_a004277_R1.H1 := by
  intro k hpos heven hle
  obtain ⟨t, ht⟩ := heven
  have hlo : 1 ≤ t := by omega
  have hhi : t ≤ 50 := by omega
  rw [ht]
  interval_cases t
  · exact A004277Certificate.gap2
  · exact A004277Certificate.gap4
  · exact A004277Certificate.gap6
  · exact A004277Certificate.gap8
  · exact A004277Certificate.gap10
  · exact A004277Certificate.gap12
  · exact A004277Certificate.gap14
  · exact A004277Certificate.gap16
  · exact A004277Certificate.gap18
  · exact A004277Certificate.gap20
  · exact A004277Certificate.gap22
  · exact A004277Certificate.gap24
  · exact A004277Certificate.gap26
  · exact A004277Certificate.gap28
  · exact A004277Certificate.gap30
  · exact A004277Certificate.gap32
  · exact A004277Certificate.gap34
  · exact A004277Certificate.gap36
  · exact A004277Certificate.gap38
  · exact A004277Certificate.gap40
  · exact A004277Certificate.gap42
  · exact A004277Certificate.gap44
  · exact A004277Certificate.gap46
  · exact A004277Certificate.gap48
  · exact A004277Certificate.gap50
  · exact A004277Certificate.gap52
  · exact A004277Certificate.gap54
  · exact A004277Certificate.gap56
  · exact A004277Certificate.gap58
  · exact A004277Certificate.gap60
  · exact A004277Certificate.gap62
  · exact A004277Certificate.gap64
  · exact A004277Certificate.gap66
  · exact A004277Certificate.gap68
  · exact A004277Certificate.gap70
  · exact A004277Certificate.gap72
  · exact A004277Certificate.gap74
  · exact A004277Certificate.gap76
  · exact A004277Certificate.gap78
  · exact A004277Certificate.gap80
  · exact A004277Certificate.gap82
  · exact A004277Certificate.gap84
  · exact A004277Certificate.gap86
  · exact A004277Certificate.gap88
  · exact A004277Certificate.gap90
  · exact A004277Certificate.gap92
  · exact A004277Certificate.gap94
  · exact A004277Certificate.gap96
  · exact A004277Certificate.gap98
  · exact A004277Certificate.gap100
