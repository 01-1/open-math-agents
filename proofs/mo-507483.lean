import OMAStatements.S_mo_507483

open OMA.S_mo_507483

namespace OMA.P_mo_507483

private lemma rpow_eq_pow_root {x : ℝ} (hx0 : 0 ≤ x) {m j : ℕ} (hm : 0 < m) (hdvd : j ∣ m) (hj : 0 < j) :
    x ^ ((1 : ℝ) / (j : ℝ)) = (x ^ ((1 : ℝ) / (m : ℝ))) ^ (m / j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hcast : ((m / j : ℕ) : ℝ) = (m : ℝ) / (j : ℝ) := Nat.cast_div hdvd hj0
  rw [hcast]
  field_simp [hm0, hj0]

private lemma f0_eq (x : ℝ) : f 0 x = 1 := by
  simp [f]

private lemma f1_eq {x : ℝ} (hx0 : 0 ≤ x) : f 1 x = 1 - 2 * x := by
  unfold f
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  have hk1 : k 1 1 = -2 := by decide
  rw [hk1]
  norm_num
  ring

private lemma f2_eq {x : ℝ} (hx0 : 0 ≤ x) :
    f 2 x = 1 + 6 * (x ^ ((1 : ℝ) / 2)) ^ 2 - 6 * (x ^ ((1 : ℝ) / 2)) := by
  unfold f
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hk1 : k 2 1 = 6 := by decide
  have hk2 : k 2 2 = -6 := by decide
  rw [hk1, hk2]
  have h1 : x ^ ((1 : ℝ) / (1 : ℕ)) = (x ^ ((1 : ℝ) / (2 : ℕ))) ^ 2 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  rw [h1]
  norm_num
  ring

private lemma f3_eq {x : ℝ} (hx0 : 0 ≤ x) :
    let t := x ^ ((1 : ℝ) / 6)
    f 3 x = 1 - 12 * t ^ 6 + 30 * t ^ 3 - 20 * t ^ 2 := by
  intro t
  unfold f
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hk1 : k 3 1 = -12 := by decide
  have hk2 : k 3 2 = 30 := by decide
  have hk3 : k 3 3 = -20 := by decide
  rw [hk1, hk2, hk3]
  have h1 : x ^ ((1 : ℝ) / (1 : ℕ)) = t ^ 6 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  have h2 : x ^ ((1 : ℝ) / (2 : ℕ)) = t ^ 3 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  have h3 : x ^ ((1 : ℝ) / (3 : ℕ)) = t ^ 2 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  rw [h1, h2, h3]
  norm_num
  ring

private lemma f4_eq {x : ℝ} (hx0 : 0 ≤ x) :
    let t := x ^ ((1 : ℝ) / 12)
    f 4 x = 1 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 := by
  intro t
  unfold f
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hk1 : k 4 1 = 20 := by decide
  have hk2 : k 4 2 = -90 := by decide
  have hk3 : k 4 3 = 140 := by decide
  have hk4 : k 4 4 = -70 := by decide
  rw [hk1, hk2, hk3, hk4]
  have h1 : x ^ ((1 : ℝ) / (1 : ℕ)) = t ^ 12 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  have h2 : x ^ ((1 : ℝ) / (2 : ℕ)) = t ^ 6 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  have h3 : x ^ ((1 : ℝ) / (3 : ℕ)) = t ^ 4 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  have h4 : x ^ ((1 : ℝ) / (4 : ℕ)) = t ^ 3 :=
    rpow_eq_pow_root hx0 (by norm_num) (by decide) (by norm_num)
  rw [h1, h2, h3, h4]
  norm_num
  ring

private lemma poly3_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |1 - 12 * t ^ 6 + 30 * t ^ 3 - 20 * t ^ 2| ≤ 1 := by
  rw [abs_le]
  constructor
  · have hid : 1 + (1 - 12 * t ^ 6 + 30 * t ^ 3 - 20 * t ^ 2) =
        (1 - t) * (2 * (1 - 2 * t) ^ 2 +
          t * (12 * (t ^ 2 + t / 2 - 3 / 4) ^ 2 + 27 * (t - 17 / 54) ^ 2 + 62 / 108)) := by ring
    have hnn : 0 ≤ (1 - t) * (2 * (1 - 2 * t) ^ 2 +
        t * (12 * (t ^ 2 + t / 2 - 3 / 4) ^ 2 + 27 * (t - 17 / 54) ^ 2 + 62 / 108)) := by
      have h1 : 0 ≤ 1 - t := by linarith
      positivity
    linarith
  · have hid : 1 - (1 - 12 * t ^ 6 + 30 * t ^ 3 - 20 * t ^ 2) =
        t ^ 2 * (12 * (t ^ 2 - 3 / 4) ^ 2 + 18 * (t - 5 / 6) ^ 2 + 3 / 4) := by ring
    have hnn : 0 ≤ t ^ 2 * (12 * (t ^ 2 - 3 / 4) ^ 2 + 18 * (t - 5 / 6) ^ 2 + 3 / 4) := by
      positivity
    linarith

private lemma poly4_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 ≤ 1 := by
  have hid : 1 - (1 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3) =
      10 * t ^ 3 * (1 - t) *
        (2 * (t ^ 4 + t ^ 3 / 2 - 2 * t ^ 2 - 5 / 4 * t + 3 / 2) ^ 2 +
         (19 / 2) * (t ^ 3 + 11 / 19 * t ^ 2 - 3 / 4 * t - 1 / 4) ^ 2 +
         (119 / 76) * (t ^ 2 + 76 / 119 * t - 1) ^ 2 +
         (128365 / 72352) * (t - 38437 / 128365) ^ 2 +
         3539101 / 19511480) := by ring
  have h1 : 0 ≤ 1 - t := by linarith
  have hnn : 0 ≤ 10 * t ^ 3 * (1 - t) *
        (2 * (t ^ 4 + t ^ 3 / 2 - 2 * t ^ 2 - 5 / 4 * t + 3 / 2) ^ 2 +
         (19 / 2) * (t ^ 3 + 11 / 19 * t ^ 2 - 3 / 4 * t - 1 / 4) ^ 2 +
         (119 / 76) * (t ^ 2 + 76 / 119 * t - 1) ^ 2 +
         (128365 / 72352) * (t - 38437 / 128365) ^ 2 +
         3539101 / 19511480) := by positivity
  linarith

private lemma poly4_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -1 ≤ 1 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 := by
  rcases le_or_gt t (3 / 4) with hle | hgt
  · let u : ℝ := (4 / 3 : ℝ) * t
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
    have hbern : 2 - 70 * t ^ 3 + 140 * t ^ 4 - 90 * t ^ 6 =
        2 * (1 - u) ^ 9 + 18 * u * (1 - u) ^ 8 + 72 * u ^ 2 * (1 - u) ^ 7 +
        (4431 / 32) * u ^ 3 * (1 - u) ^ 6 + (7623 / 64) * u ^ 4 * (1 - u) ^ 5 +
        (1953 / 64) * u ^ 5 * (1 - u) ^ 4 + (8859 / 2048) * u ^ 6 * (1 - u) ^ 3 +
        (49041 / 2048) * u ^ 7 * (1 - u) ^ 2 + (29169 / 2048) * u ^ 8 * (1 - u) +
        (1531 / 2048) * u ^ 9 := by
      dsimp [u]
      ring
    have hnn : 0 ≤ 2 - 70 * t ^ 3 + 140 * t ^ 4 - 90 * t ^ 6 := by
      rw [hbern]; positivity
    have ht12 : 0 ≤ 20 * t ^ 12 := by positivity
    linarith
  · let s : ℝ := 1 - t
    let u : ℝ := 4 * s
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs4 : 0 ≤ 1 - 4 * s := by dsimp [s]; linarith
    have hs9 : 0 ≤ 9 - 4 * s := by dsimp [s]; linarith
    have hs11 : 0 ≤ 11 / 2 - s := by dsimp [s]; linarith
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
    have hsplit : 2 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 =
        (2 - 50 * s + 600 * s ^ 2 - 3090 * s ^ 3 + 8690 * s ^ 4 - 15300 * s ^ 5 + 14430 * s ^ 6) +
        3960 * s ^ 6 * (1 - 4 * s) + 1100 * s ^ 8 * (9 - 4 * s) +
        240 * s ^ 10 * (11 / 2 - s) + 20 * s ^ 12 := by
      dsimp [s]
      ring
    have hbern : 2 - 50 * s + 600 * s ^ 2 - 3090 * s ^ 3 + 8690 * s ^ 4 -
          15300 * s ^ 5 + 14430 * s ^ 6 =
        2 * (1 - u) ^ 7 + (3 / 2) * u * (1 - u) ^ 6 + (9 / 2) * u ^ 2 * (1 - u) ^ 5 +
        (695 / 32) * u ^ 3 * (1 - u) ^ 4 + (4585 / 128) * u ^ 4 * (1 - u) ^ 3 +
        (6837 / 256) * u ^ 5 * (1 - u) ^ 2 + (18127 / 2048) * u ^ 6 * (1 - u) +
        (2551 / 2048) * u ^ 7 := by
      dsimp [u]
      ring
    have hnn1 : 0 ≤ 2 - 50 * s + 600 * s ^ 2 - 3090 * s ^ 3 + 8690 * s ^ 4 -
        15300 * s ^ 5 + 14430 * s ^ 6 := by
      rw [hbern]; positivity
    have hnn2 : 0 ≤ 3960 * s ^ 6 * (1 - 4 * s) + 1100 * s ^ 8 * (9 - 4 * s) +
        240 * s ^ 10 * (11 / 2 - s) + 20 * s ^ 12 := by positivity
    linarith

private lemma main_proof (n : ℕ) (hn : n ≤ 4) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |f n x| ≤ 1 := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [f0_eq]; norm_num
  · rw [f1_eq hx0, abs_le]; constructor <;> linarith
  · rw [f2_eq hx0, abs_le]
    set t := x ^ ((1 : ℝ) / 2)
    have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
    have ht1 : t ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
    constructor
    · nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith
  · rw [f3_eq hx0]
    exact poly3_bounds (Real.rpow_nonneg hx0 _) (Real.rpow_le_one hx0 hx1 (by norm_num))
  · rw [f4_eq hx0, abs_le]
    exact ⟨poly4_lower (Real.rpow_nonneg hx0 _) (Real.rpow_le_one hx0 hx1 (by norm_num)),
      poly4_upper (Real.rpow_nonneg hx0 _) (Real.rpow_le_one hx0 hx1 (by norm_num))⟩

end OMA.P_mo_507483

theorem OMA.solution : type_of% @OMA.S_mo_507483.main :=
  fun n hn x hx0 hx1 => OMA.P_mo_507483.main_proof n hn x hx0 hx1
