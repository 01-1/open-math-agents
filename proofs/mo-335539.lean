import OMAStatements.S_mo_335539

namespace OMA.X_mo_335539
open Polynomial

noncomputable def P (n : ℕ) : ℤ[X] := ∏ i ∈ Finset.Icc 1 n, (1 - X ^ i) ^ i

theorem pstep (n : ℕ) : P (n + 1) = P n * (1 - X ^ (n + 1)) ^ (n + 1) := by
  unfold P; rw [Finset.prod_Icc_succ_top (by omega)]

theorem mulc {a a' b b' : ℤ[X]} (ha : X ^ 10 ∣ a - a') (hb : X ^ 10 ∣ b - b') :
    X ^ 10 ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

theorem trans' {a b c : ℤ[X]} (h1 : X ^ 10 ∣ a - b) (h2 : X ^ 10 ∣ b - c) : X ^ 10 ∣ a - c := by
  have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this


theorem f1 : X ^ 10 ∣ (1 - X ^ 1) ^ 1 - ((1) * 1 + (-1) * X : ℤ[X]) := ⟨0, by ring⟩

theorem t1 : X ^ 10 ∣ ((1) * 1 : ℤ[X]) * ((1) * 1 + (-1) * X : ℤ[X]) - ((1) * 1 + (-1) * X : ℤ[X]) := ⟨0, by ring⟩

theorem f2 : X ^ 10 ∣ (1 - X ^ 2) ^ 2 - ((1) * 1 + (-2) * X ^ 2 + (1) * X ^ 4 : ℤ[X]) := ⟨0, by ring⟩

theorem t2 : X ^ 10 ∣ ((1) * 1 + (-1) * X : ℤ[X]) * ((1) * 1 + (-2) * X ^ 2 + (1) * X ^ 4 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (2) * X ^ 3 + (1) * X ^ 4 + (-1) * X ^ 5 : ℤ[X]) := ⟨0, by ring⟩

theorem f3 : X ^ 10 ∣ (1 - X ^ 3) ^ 3 - ((1) * 1 + (-3) * X ^ 3 + (3) * X ^ 6 + (-1) * X ^ 9 : ℤ[X]) := ⟨0, by ring⟩

theorem t3 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (2) * X ^ 3 + (1) * X ^ 4 + (-1) * X ^ 5 : ℤ[X]) * ((1) * 1 + (-3) * X ^ 3 + (3) * X ^ 6 + (-1) * X ^ 9 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 4 + (5) * X ^ 5 + (-3) * X ^ 6 + (-6) * X ^ 7 + (-3) * X ^ 8 + (5) * X ^ 9 : ℤ[X]) := ⟨((4) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (1) * X ^ 4 : ℤ[X]), by ring⟩

theorem f4 : X ^ 10 ∣ (1 - X ^ 4) ^ 4 - ((1) * 1 + (-4) * X ^ 4 + (6) * X ^ 8 : ℤ[X]) := ⟨((-4) * X ^ 2 + (1) * X ^ 6 : ℤ[X]), by ring⟩

theorem t4 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 4 + (5) * X ^ 5 + (-3) * X ^ 6 + (-6) * X ^ 7 + (-3) * X ^ 8 + (5) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-4) * X ^ 4 + (6) * X ^ 8 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (9) * X ^ 5 + (5) * X ^ 6 + (-2) * X ^ 7 + (-13) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) := ⟨((18) * X + (36) * X ^ 2 + (10) * X ^ 3 + (-18) * X ^ 4 + (-36) * X ^ 5 + (-18) * X ^ 6 + (30) * X ^ 7 : ℤ[X]), by ring⟩

theorem f5 : X ^ 10 ∣ (1 - X ^ 5) ^ 5 - ((1) * 1 + (-5) * X ^ 5 : ℤ[X]) := ⟨((10) * 1 + (-10) * X ^ 5 + (5) * X ^ 10 + (-1) * X ^ 15 : ℤ[X]), by ring⟩

theorem t5 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (9) * X ^ 5 + (5) * X ^ 6 + (-2) * X ^ 7 + (-13) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-5) * X ^ 5 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (10) * X ^ 6 + (8) * X ^ 7 + (-8) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) := ⟨((-45) * 1 + (-25) * X + (10) * X ^ 2 + (65) * X ^ 3 + (105) * X ^ 4 : ℤ[X]), by ring⟩

theorem f6 : X ^ 10 ∣ (1 - X ^ 6) ^ 6 - ((1) * 1 + (-6) * X ^ 6 : ℤ[X]) := ⟨((15) * X ^ 2 + (-20) * X ^ 8 + (15) * X ^ 14 + (-6) * X ^ 20 + (1) * X ^ 26 : ℤ[X]), by ring⟩

theorem t6 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (10) * X ^ 6 + (8) * X ^ 7 + (-8) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-6) * X ^ 6 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (14) * X ^ 7 + (4) * X ^ 8 + (-15) * X ^ 9 : ℤ[X]) := ⟨((-24) * X + (-60) * X ^ 2 + (-48) * X ^ 3 + (48) * X ^ 4 + (126) * X ^ 5 : ℤ[X]), by ring⟩

theorem f7 : X ^ 10 ∣ (1 - X ^ 7) ^ 7 - ((1) * 1 + (-7) * X ^ 7 : ℤ[X]) := ⟨((21) * X ^ 4 + (-35) * X ^ 11 + (35) * X ^ 18 + (-21) * X ^ 25 + (7) * X ^ 32 + (-1) * X ^ 39 : ℤ[X]), by ring⟩

theorem t7 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (14) * X ^ 7 + (4) * X ^ 8 + (-15) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-7) * X ^ 7 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (11) * X ^ 8 + (-1) * X ^ 9 : ℤ[X]) := ⟨((7) * 1 + (-28) * X ^ 2 + (-28) * X ^ 3 + (-98) * X ^ 4 + (-28) * X ^ 5 + (105) * X ^ 6 : ℤ[X]), by ring⟩

theorem f8 : X ^ 10 ∣ (1 - X ^ 8) ^ 8 - ((1) * 1 + (-8) * X ^ 8 : ℤ[X]) := ⟨((28) * X ^ 6 + (-56) * X ^ 14 + (70) * X ^ 22 + (-56) * X ^ 30 + (28) * X ^ 38 + (-8) * X ^ 46 + (1) * X ^ 54 : ℤ[X]), by ring⟩

theorem t8 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (11) * X ^ 8 + (-1) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-8) * X ^ 8 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (7) * X ^ 9 : ℤ[X]) := ⟨((16) * 1 + (8) * X + (-32) * X ^ 3 + (-32) * X ^ 4 + (-56) * X ^ 5 + (-88) * X ^ 6 + (8) * X ^ 7 : ℤ[X]), by ring⟩

theorem f9 : X ^ 10 ∣ (1 - X ^ 9) ^ 9 - ((1) * 1 + (-9) * X ^ 9 : ℤ[X]) := ⟨((36) * X ^ 8 + (-84) * X ^ 17 + (126) * X ^ 26 + (-126) * X ^ 35 + (84) * X ^ 44 + (-36) * X ^ 53 + (9) * X ^ 62 + (-1) * X ^ 71 : ℤ[X]), by ring⟩

theorem t9 : X ^ 10 ∣ ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (7) * X ^ 9 : ℤ[X]) * ((1) * 1 + (-9) * X ^ 9 : ℤ[X]) - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (-2) * X ^ 9 : ℤ[X]) := ⟨((9) * 1 + (18) * X + (9) * X ^ 2 + (-36) * X ^ 4 + (-36) * X ^ 5 + (-63) * X ^ 6 + (-27) * X ^ 7 + (-63) * X ^ 8 : ℤ[X]), by ring⟩

theorem p1 : X ^ 10 ∣ P 1 - ((1) * 1 + (-1) * X : ℤ[X]) := by
  have h : P 1 = (1 - X ^ 1) ^ 1 := by unfold P; simp
  rw [h]; exact f1

theorem p2 : X ^ 10 ∣ P 2 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (2) * X ^ 3 + (1) * X ^ 4 + (-1) * X ^ 5 : ℤ[X]) := by
  rw [pstep 1]; exact trans' (mulc p1 f2) t2

theorem p3 : X ^ 10 ∣ P 3 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 4 + (5) * X ^ 5 + (-3) * X ^ 6 + (-6) * X ^ 7 + (-3) * X ^ 8 + (5) * X ^ 9 : ℤ[X]) := by
  rw [pstep 2]; exact trans' (mulc p2 f3) t3

theorem p4 : X ^ 10 ∣ P 4 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (9) * X ^ 5 + (5) * X ^ 6 + (-2) * X ^ 7 + (-13) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) := by
  rw [pstep 3]; exact trans' (mulc p3 f4) t4

theorem p5 : X ^ 10 ∣ P 5 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (10) * X ^ 6 + (8) * X ^ 7 + (-8) * X ^ 8 + (-21) * X ^ 9 : ℤ[X]) := by
  rw [pstep 4]; exact trans' (mulc p4 f5) t5

theorem p6 : X ^ 10 ∣ P 6 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (14) * X ^ 7 + (4) * X ^ 8 + (-15) * X ^ 9 : ℤ[X]) := by
  rw [pstep 5]; exact trans' (mulc p5 f6) t6

theorem p7 : X ^ 10 ∣ P 7 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (11) * X ^ 8 + (-1) * X ^ 9 : ℤ[X]) := by
  rw [pstep 6]; exact trans' (mulc p6 f7) t7

theorem p8 : X ^ 10 ∣ P 8 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (7) * X ^ 9 : ℤ[X]) := by
  rw [pstep 7]; exact trans' (mulc p7 f8) t8

theorem p9 : X ^ 10 ∣ P 9 - ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (-2) * X ^ 9 : ℤ[X]) := by
  rw [pstep 8]; exact trans' (mulc p8 f9) t9

noncomputable def T9 : ℤ[X] := ((1) * 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + (4) * X ^ 5 + (4) * X ^ 6 + (7) * X ^ 7 + (3) * X ^ 8 + (-2) * X ^ 9 : ℤ[X])

theorem tail (m : ℕ) (hm : 10 ≤ m) : X ^ 10 ∣ (1 - X ^ m : ℤ[X]) ^ m - 1 := by
  have h := sub_dvd_pow_sub_pow (1 - X ^ m : ℤ[X]) 1 m
  rw [one_pow, sub_sub_cancel_left, neg_dvd] at h
  exact (pow_dvd_pow X hm).trans h

theorem big (N : ℕ) (hN : 9 ≤ N) : X ^ 10 ∣ P N - T9 := by
  induction N, hN using Nat.le_induction with
  | base => exact p9
  | succ n hn ih =>
    rw [pstep n]
    have := mulc ih (tail (n + 1) (by omega))
    rwa [mul_one] at this

end OMA.X_mo_335539

open Polynomial OMA.X_mo_335539 in
theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  obtain ⟨Q, hQ⟩ := big N hN
  have h1 : (P N).coeff k - T9.coeff k = 0 := by
    rw [← coeff_sub, hQ, coeff_X_pow_mul']; simp; omega
  have h2 : T9.coeff k = OMA.S_mo_335539.claimed k := by
    unfold T9
    interval_cases k <;> simp [coeff_X, coeff_one, coeff_X_pow, OMA.S_mo_335539.claimed]
  show (P N).coeff k = _
  omega
