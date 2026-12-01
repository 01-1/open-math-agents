import OMAReductions.R_OeisA249609_conjecture_R2

/-!
Step `OeisA249609.conjecture.R2.H1`: hypothesis H1 of the merged reduction
`OeisA249609.conjecture.R2` (@julianibarz) -- the binary weight of the second binomial
coefficient of a row `2 ^ e + d` when the three product blocks fit without carry.

The proof is a two-step padded-digit computation.  The numerator
`(2 ^ e + d) * (2 ^ e + d - 1) = 2 ^ (2e) + 2 ^ e * (2d - 1) + d * (d - 1)` has three
binary blocks that do not overlap, so the weight of the coefficient is the sum of the
weights of the blocks, and each block has its own elementary weight:
`w (2 ^ (2e)) = 1`, `w (2 ^ e * (2d - 1)) = w (2d - 1) = 1 + w (d - 1)` (appending a one
bit) and `w (d * (d - 1)) = w (2 * C(d,2)) = w (C(d,2))` (appending a zero bit).

The padded digit concatenation lemma is the one already merged in
`reductions/OeisA249609.conjecture.R1.H2.R1.H1.R1.lean`; it is reproduced here because a
step file may only import its own parent reduction, and it is reused with attribution.
-/

namespace OMA.A249609R2H1

open Nat

/-- Padded binary concatenation: a low block that fits in `w` bits adds its own number
of one-bits to the weight of the high block. -/
lemma ones_append (x w c : ℕ) (hc : c < 2 ^ w) :
    (Nat.digits 2 (x * 2 ^ w + c)).count 1 =
      (Nat.digits 2 x).count 1 + (Nat.digits 2 c).count 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hlen : (Nat.digits 2 c).length ≤ w :=
    (Nat.digits_length_le_iff (by norm_num : 1 < 2) c).mpr hc
  have h := Nat.digits_append_zeroes_append_digits (b := 2)
    (k := w - (Nat.digits 2 c).length) (m := x) (n := c)
    (by norm_num) (Nat.pos_of_ne_zero hx)
  rw [show (Nat.digits 2 c).length + (w - (Nat.digits 2 c).length) = w by omega] at h
  have key := congrArg (List.count 1) h
  have hz : (List.replicate (w - (Nat.digits 2 c).length) 0).count 1 = 0 := by
    rw [List.count_replicate]
    simp
  rw [List.count_append, List.count_append, hz, Nat.add_zero] at key
  rw [show x * 2 ^ w + c = c + 2 ^ w * x by ring, ← key]
  ring

/-- Twice the second binomial coefficient is the falling product. -/
lemma two_mul_choose_two {n : ℕ} (hn : 0 < n) : 2 * (n.choose 2) = n * (n - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) 1
  rw [Nat.sub_add_cancel hn, Nat.choose_one_right] at h
  rw [h, Nat.mul_comm]

/-- `2 ^ k * 2 = 2 ^ (k + 1)`. -/
lemma pow_mul_two (k : ℕ) : 2 ^ k * 2 = 2 ^ (k + 1) := by
  rw [Nat.pow_succ]

/-- The falling product of the row `2 ^ e + d` splits into three disjoint binary blocks. -/
lemma blocks {e d : ℕ} (he : 1 ≤ e) (hd : 0 < d) :
    (2 ^ e + d).choose 2 =
      2 ^ (2 * e - 1) + (2 * d - 1) * 2 ^ (e - 1) + d.choose 2 := by
  have hpos : 0 < 2 ^ e + d := by positivity
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
  rw [two_mul_choose_two hpos]
  -- elementary block identities
  have hA : 2 ^ e * 2 ^ e = 2 ^ (2 * e) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 * 2 ^ (2 * e - 1) = 2 ^ (2 * e) := by
    rw [Nat.mul_comm, pow_mul_two]; congr 1; omega
  have hp2' : 2 ^ (e - 1) * 2 = 2 ^ e := pow_mul_two (e - 1) |>.trans (by congr 1; omega)
  have hS : (2 * d - 1).succ = 2 * d := by omega
  have hD : (d - 1).succ = d := by omega
  have hAd : (2 ^ e + d - 1).succ = 2 ^ e + d := by omega
  -- the middle block is `2 ^ e * (2 d - 1)` and the low block is `d * (d - 1)`
  have h2B : 2 * ((2 * d - 1) * 2 ^ (e - 1)) = 2 ^ e * (2 * d - 1) := by
    rw [Nat.mul_comm 2 ((2 * d - 1) * 2 ^ (e - 1)), Nat.mul_assoc, hp2', Nat.mul_comm]
  have hc2 : 2 * d.choose 2 = d * (d - 1) := two_mul_choose_two hd
  -- both sides of the target, plus `2 ^ e + d`, are the square `(2 ^ e + d) ^ 2`
  have key1 : (2 ^ e + d) * (2 ^ e + d - 1) + (2 ^ e + d) = (2 ^ e + d) * (2 ^ e + d) := by
    rw [← Nat.mul_succ, hAd]
  have key2 : 2 ^ e * 2 ^ e + 2 ^ e * (2 * d - 1) + d * (d - 1) + (2 ^ e + d) =
      (2 ^ e + d) * (2 ^ e + d) := by
    have hsplit : 2 ^ e * (2 * d - 1) + 2 ^ e = 2 ^ e * (2 * d) := by
      rw [← Nat.mul_succ, hS]
    have hdd : d * (d - 1) + d = d * d := by
      rw [← Nat.mul_succ, hD]
    have hregroup : 2 ^ e * 2 ^ e + 2 ^ e * (2 * d - 1) + d * (d - 1) + (2 ^ e + d) =
        2 ^ e * 2 ^ e + (2 ^ e * (2 * d - 1) + 2 ^ e) + (d * (d - 1) + d) := by
      ring
    rw [hregroup, hsplit, hdd, show 2 * d = d + d by ring]
    ring
  have htop : (2 ^ e + d) * (2 ^ e + d - 1) =
      2 ^ e * 2 ^ e + 2 ^ e * (2 * d - 1) + d * (d - 1) := by
    have := key1.trans key2.symm
    omega
  have hfin : 2 * (2 ^ (2 * e - 1) + (2 * d - 1) * 2 ^ (e - 1) + d.choose 2) =
      2 ^ e * 2 ^ e + 2 ^ e * (2 * d - 1) + d * (d - 1) := by
    have e1 : 2 * (2 ^ (2 * e - 1) + (2 * d - 1) * 2 ^ (e - 1) + d.choose 2) =
        2 * 2 ^ (2 * e - 1) + 2 * ((2 * d - 1) * 2 ^ (e - 1)) + 2 * d.choose 2 := by
      ring
    rw [e1, hp1, h2B, hc2, hA]
  rw [hfin, htop]

end OMA.A249609R2H1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := by
  intro e d hd h1 h2
  -- `e ≥ 1`: otherwise `2 ^ e = 1` forces `d = 0`
  have he : 1 ≤ e := by
    by_contra hlt
    have h0 : e = 0 := by omega
    subst h0
    norm_num at h1
    omega
  -- the middle block fits below the top block, and the low block below the middle one
  have hC : d.choose 2 < 2 ^ (e - 1) := by
    have h2C : 2 * d.choose 2 = d * (d - 1) := OMA.A249609R2H1.two_mul_choose_two hd
    have h2e : 2 * 2 ^ (e - 1) = 2 ^ e := by
      rw [Nat.mul_comm, OMA.A249609R2H1.pow_mul_two]; congr 1; omega
    have hlt : 2 * d.choose 2 < 2 * 2 ^ (e - 1) := by
      rw [h2C, h2e]; exact h2
    omega
  have hBC : (2 * d - 1) * 2 ^ (e - 1) + d.choose 2 < 2 ^ (2 * e - 1) := by
    have hSle : 2 * d - 1 ≤ 2 ^ e - 1 := by omega
    have hmul : (2 * d - 1) * 2 ^ (e - 1) ≤ (2 ^ e - 1) * 2 ^ (e - 1) := by
      have h' : 2 ^ (e - 1) * (2 * d - 1) ≤ 2 ^ (e - 1) * (2 ^ e - 1) :=
        mul_le_mul_right hSle _
      rwa [Nat.mul_comm (2 ^ (e - 1)), Nat.mul_comm (2 ^ (e - 1))] at h'
    have hlt : (2 * d - 1) * 2 ^ (e - 1) + d.choose 2 <
        (2 ^ e - 1) * 2 ^ (e - 1) + 2 ^ (e - 1) :=
      add_lt_add_of_le_of_lt hmul hC
    have hsucc : (2 ^ e - 1) * 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e * 2 ^ (e - 1) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hpow : 2 ^ e * 2 ^ (e - 1) = 2 ^ (2 * e - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact hlt.trans_eq (hsucc.trans hpow)
  -- digit computation: three disjoint blocks
  rw [OMA.A249609R2H1.blocks he hd]
  have h1ones : (Nat.digits 2 1).count 1 = 1 := by
    rw [Nat.digits_of_lt 2 1 (by norm_num) (by norm_num)]
    rfl
  rw [show (2 : ℕ) ^ (2 * e - 1) = 1 * 2 ^ (2 * e - 1) from (Nat.one_mul _).symm]
  rw [Nat.add_assoc]
  rw [OMA.A249609R2H1.ones_append 1 (2 * e - 1) _ hBC, h1ones]
  rw [OMA.A249609R2H1.ones_append (2 * d - 1) (e - 1) (d.choose 2) hC]
  rw [show 2 * d - 1 = (d - 1) * 2 ^ 1 + 1 by omega]
  rw [OMA.A249609R2H1.ones_append (d - 1) 1 1 (by norm_num), h1ones]
  ring
