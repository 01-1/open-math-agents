import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# The forced last prime is at least 31

`R2.H2` asks for the exclusion of the single quotient that a nonempty set `T`
of odd primes leaves as a candidate completion:
  p = ((n - a) / gap).toNat,   gap = (b / n + 1) * n - b,
with `n = prod r`, `a = prod (r - 1)`, `b = a + sum_r prod_{q != r} q`.
Writing `s = sum_r prod_{q != r} q` and `x = (s - n) / (n - a)` (the excess of
the reciprocal mass `sum_r 1/r` over one, normalized by `n - a`), one has
`gap = (n - a) * (1 - x)` and `p = floor (1 / (1 - x))`.

H1 is the exclusion in the surviving region `30 s + 29 a >= 59 n`, which is
`x >= 29 / 30`.  H2 is the arithmetic input `n <= b` (the normalized mass
`b / n` is at least one).

The complementary region `30 s + 29 a < 59 n` is proved here.  There
`n <= b < 2 n`, so `b / n = 1` and `gap = 2 n - b`, while `n - a < 30 gap`,
so the candidate is at most 29.  But the candidate exceeds every `r in T`,
and the only odd primes below 29 are `3, 5, 7, 11, 13, 17, 19, 23`; their
reciprocal sum is `0.9989... < 1`, so for `T` inside them `s < n`, hence
`gap = (n - a) + (n - s) > n - a` and the candidate is zero, never prime.
So `p >= 31` throughout the `R2.H2` tree, and the surviving region of the
step shrinks from `x >= 4 / 5` (`R2.H2.R1`, PR #171522, and the root
reduction R3, PR #163421) to `x >= 29 / 30`.

The scaffolding is the merged `R2`, and the shape of the `p <= 4` argument
is @Dolcruz's R2.H2.R1 step.
-/

namespace OMA.R_oeis_a000961_R2_H2_R2
open Finset

def H1 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  59 * n ≤ 30 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 29 * a →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

def H2 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  (∏ r ∈ T, (r : ℤ)) ≤
    (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)

lemma three_le (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r) :
    ∀ r ∈ T, 3 ≤ r := by
  intro r hr
  have h2 : 2 ≤ r := (hall r hr).1.two_le
  have hne : r ≠ 2 := by
    intro h
    have ho : Odd 2 := h ▸ (hall r hr).2
    obtain ⟨k, hk⟩ := ho
    omega
  omega

lemma a_lt_n (T : Finset ℕ) (hT : T.Nonempty) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) < ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_lt_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith
  · obtain ⟨r, hr⟩ := hT
    refine ⟨r, hr, ?_⟩
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith

set_option maxRecDepth 20000 in
lemma small_support_nat (T : Finset ℕ) (hsub : T ⊆ ({3,5,7,11,13,17,19,23} : Finset ℕ)) :
    (∑ r ∈ T, ∏ q ∈ T.erase r, q) < ∏ r ∈ T, r := by
  have hall : ∀ U ∈ ({3,5,7,11,13,17,19,23} : Finset ℕ).powerset,
      (∑ r ∈ U, ∏ q ∈ U.erase r, q) < ∏ r ∈ U, r := by decide
  exact hall T (Finset.mem_powerset.mpr hsub)

lemma small_support (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hle : ∀ r ∈ T, r < 29) :
    (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) < ∏ r ∈ T, (r : ℤ) := by
  have hsub : T ⊆ ({3,5,7,11,13,17,19,23} : Finset ℕ) := by
    intro r hr
    have hP8 : (Finset.range 29).filter (fun n => n.Prime ∧ Odd n) =
        ({3,5,7,11,13,17,19,23} : Finset ℕ) := by decide
    rw [← hP8]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hle r hr; omega), hall r hr⟩
  have hnat := small_support_nat T hsub
  calc (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
      = ((∑ r ∈ T, ∏ q ∈ T.erase r, q : ℕ) : ℤ) := by push_cast; ring
    _ < ((∏ r ∈ T, r : ℕ) : ℤ) := by exact_mod_cast hnat
    _ = ∏ r ∈ T, (r : ℤ) := by push_cast; ring

lemma q_le_twenty_nine (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 30 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        29 * (∏ r ∈ T, ((r : ℤ) - 1)) < 59 * (∏ r ∈ T, (r : ℤ))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ 29 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set b : ℤ := a + s with hb
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
  have halt : a < n := by rw [ha, hn]; exact a_lt_n T hT h3
  have hS' : 30 * s + 29 * a < 59 * n := by rw [hs, ha, hn]; exact hS
  have hbge' : n ≤ b := by rw [hb, hs, ha, hn]; exact hbge
  have hb2 : b < 2 * n := by nlinarith
  have hbdiv : b / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hpos : (0 : ℤ) < (1 + 1) * n - b := by linarith
  rw [hbdiv]
  have h30 : (n - a) / ((1 + 1) * n - b) < 30 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]
    linarith
  have h0 : (0 : ℤ) ≤ (n - a) / ((1 + 1) * n - b) :=
    Int.ediv_nonneg (by linarith) (by linarith)
  omega

lemma q_eq_zero (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hle : ∀ r ∈ T, r < 29)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 30 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        29 * (∏ r ∈ T, ((r : ℤ) - 1)) < 59 * (∏ r ∈ T, (r : ℤ))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) = 0 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set b : ℤ := a + s with hb
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
  have halt : a < n := by rw [ha, hn]; exact a_lt_n T hT h3
  have hS' : 30 * s + 29 * a < 59 * n := by rw [hs, ha, hn]; exact hS
  have hbge' : n ≤ b := by rw [hb, hs, ha, hn]; exact hbge
  have hb2 : b < 2 * n := by nlinarith
  have hbdiv : b / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hsn : s < n := by rw [hs, hn]; exact small_support T hall hle
  have hzero : (n - a) / ((b / n + 1) * n - b) = 0 := by
    rw [hbdiv]
    have hform : (1 + 1) * n - b = (n - a) + (n - s) := by linarith
    rw [hform]
    exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
  rw [hzero]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2.H2 := by
  intro h1 h2 T hTne hall
  dsimp only
  by_cases hcase : 59 * (∏ r ∈ T, (r : ℤ)) ≤
      30 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 29 * (∏ r ∈ T, ((r : ℤ) - 1))
  · intro hgap hlt hjac hp
    exact h1 T hTne hall hcase hgap hlt hjac hp
  · intro hgap hlt hjac hp
    have hS : 30 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        29 * (∏ r ∈ T, ((r : ℤ) - 1)) < 59 * (∏ r ∈ T, (r : ℤ)) := by omega
    have hbge : (∏ r ∈ T, (r : ℤ)) ≤
        (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
      h2 T hTne hall
    set P : ℕ := (let n := ∏ r ∈ T, (r : ℤ)
      let a := ∏ r ∈ T, ((r : ℤ) - 1)
      let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
      let gap := (b / n + 1) * n - b
      ((n - a) / gap).toNat) with hP
    have hP29 : P ≤ 29 := q_le_twenty_nine T hTne hall hbge hS
    have hltP : ∀ r ∈ T, r < P := hlt
    have hle29 : ∀ r ∈ T, r < 29 := by
      intro r hr
      have h := hltP r hr
      omega
    have hP0 : P = 0 := q_eq_zero T hTne hall hle29 hbge hS
    have hp' : P.Prime := hp
    have hp2 : 2 ≤ P := hp'.two_le
    omega

end OMA.R_oeis_a000961_R2_H2_R2
