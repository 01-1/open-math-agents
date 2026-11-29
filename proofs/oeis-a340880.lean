import OMAStatements.S_oeis_a340880
import Mathlib

/-!
OEIS A340880. With `x = 1 + q`, the sums satisfy `R (n + 1) = (x ^ n - 1) * R n + x ^ (n (n + 1) / 2)`.
Modulo `N` the powers of `x` are eventually periodic (pigeonhole), say `x ^ (m + p) = x ^ m` for
`m ≥ b`; then both coefficients of the recurrence are periodic in `n` with period `2 p` from `b` on.
A second pigeonhole on the values `R (b + 2 p s)` modulo `N` gives two indices with equal values,
and the recurrence propagates the equality to all later indices.
-/

namespace OMA.A340880

open OMA.S_oeis_a340880

lemma R_succ (q : ℤ) (n : ℕ) :
    R q (n + 1) = ((1 + q) ^ n - 1) * R q n + (1 + q) ^ (n * (n + 1) / 2) := by
  unfold R
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hk; omega)]
  ring

lemma exists_lt_map_eq {β : Type*} [Finite β] (f : ℕ → β) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨i, j, hlt, h⟩
  · exact ⟨j, i, hlt, h.symm⟩

lemma key {A : Type*} [CommRing A] [Finite A] (y : A) (r : ℕ → A)
    (hrec : ∀ n, r (n + 1) = (y ^ n - 1) * r n + y ^ (n * (n + 1) / 2)) :
    ∃ B P : ℕ, 0 < B ∧ 0 < P ∧ ∀ n ≥ B, r (n + P) = r n := by
  obtain ⟨i, j, hij, hpow⟩ := exists_lt_map_eq (fun m => y ^ m)
  obtain ⟨P0, rfl⟩ : ∃ P0, j = i + P0 := ⟨j - i, by omega⟩
  have hP0 : 0 < P0 := by omega
  have hpow' : y ^ i = y ^ (i + P0) := hpow
  have hper : ∀ m, i ≤ m → y ^ (m + P0) = y ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
    calc y ^ (i + d + P0) = y ^ (i + P0) * y ^ d := by rw [← pow_add]; congr 1; omega
      _ = y ^ i * y ^ d := by rw [← hpow']
      _ = y ^ (i + d) := by rw [← pow_add]
  have hper' : ∀ t m, i ≤ m → y ^ (m + t * P0) = y ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      have e : m + (t + 1) * P0 = (m + t * P0) + P0 := by ring
      rw [e, hper _ (by omega), ih m hm]
  have hT : ∀ n s : ℕ, (n + 2 * P0 * s) * (n + 2 * P0 * s + 1) / 2 =
      n * (n + 1) / 2 + (s * (2 * n + 2 * P0 * s + 1)) * P0 := by
    intro n s
    have h1 : (n + 2 * P0 * s) * (n + 2 * P0 * s + 1) =
        n * (n + 1) + 2 * ((s * (2 * n + 2 * P0 * s + 1)) * P0) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have hTn : ∀ n : ℕ, n ≤ n * (n + 1) / 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have hc : ∀ s n, i ≤ n → y ^ (n + 2 * P0 * s) = y ^ n := by
    intro s n hn
    have e : n + 2 * P0 * s = n + (2 * s) * P0 := by ring
    rw [e]; exact hper' _ _ hn
  have hd : ∀ s n, i ≤ n →
      y ^ ((n + 2 * P0 * s) * (n + 2 * P0 * s + 1) / 2) = y ^ (n * (n + 1) / 2) := by
    intro s n hn
    rw [hT]; exact hper' _ _ (le_trans hn (hTn n))
  obtain ⟨s1, s2, hs, hr⟩ := exists_lt_map_eq (fun s => r (i + 2 * P0 * s))
  obtain ⟨d, rfl⟩ : ∃ d, s2 = s1 + d := ⟨s2 - s1, by omega⟩
  have hd0 : 0 < d := by omega
  have hr' : r (i + 2 * P0 * s1) = r (i + 2 * P0 * (s1 + d)) := hr
  have hmain : ∀ n, i + 2 * P0 * s1 ≤ n → r (n + 2 * P0 * d) = r n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have e : i + 2 * P0 * s1 + 2 * P0 * d = i + 2 * P0 * (s1 + d) := by ring
      rw [e]; exact hr'.symm
    | succ n hn ih =>
      have e : n + 1 + 2 * P0 * d = (n + 2 * P0 * d) + 1 := by ring
      rw [e, hrec, hrec, ih, hc d n (by omega), hd d n (by omega)]
  refine ⟨i + 2 * P0 * s1 + 1, 2 * P0 * d, by omega,
    Nat.mul_pos (Nat.mul_pos (by norm_num) hP0) hd0, ?_⟩
  intro n hn
  exact hmain n (by omega)

end OMA.A340880

open OMA.S_oeis_a340880 OMA.A340880 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340880.main := by
  intro q N hN
  have hM : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  haveI : NeZero N.natAbs := ⟨hM⟩
  have hrec : ∀ n, ((R q (n + 1) : ℤ) : ZMod N.natAbs) =
      (((1 + q : ℤ) : ZMod N.natAbs) ^ n - 1) * ((R q n : ℤ) : ZMod N.natAbs) +
        ((1 + q : ℤ) : ZMod N.natAbs) ^ (n * (n + 1) / 2) := by
    intro n
    rw [R_succ]
    push_cast
    try ring
  obtain ⟨B, P, hB, hP, h⟩ := key ((1 + q : ℤ) : ZMod N.natAbs)
    (fun n => ((R q n : ℤ) : ZMod N.natAbs)) hrec
  refine ⟨B, P, hB, hP, fun n hn => ?_⟩
  have h1 : ((R q (n + P) : ℤ) : ZMod N.natAbs) = ((R q n : ℤ) : ZMod N.natAbs) := h n hn
  have h2 : R q (n + P) ≡ R q n [ZMOD (N.natAbs : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
  rw [Int.modEq_iff_dvd] at h2 ⊢
  exact Int.natAbs_dvd.mp h2
