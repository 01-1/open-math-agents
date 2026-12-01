import OMAStatements.S_mo_357402

namespace OMA.S_mo_357402

private noncomputable def slopeGap {n : ℕ} (x v : Fin n → ℝ) (j : Fin (n - 2)) : ℝ :=
  (v ⟨j.val + 2, by omega⟩ - v ⟨j.val + 1, by omega⟩) /
    (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
  (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩) /
    (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)

private noncomputable def maxGap {n : ℕ} (hn : 3 ≤ n) (x v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - 2) =>
    |slopeGap x v j| / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩)

private theorem tridiagonal_bound {n : ℕ} (hn : 3 ≤ n) (x v m : Fin n → ℝ)
    (hx : StrictMono x) (hfirst : m ⟨0, by omega⟩ = 0)
    (hlast : m ⟨n - 1, by omega⟩ = 0)
    (hrow : ∀ j : Fin (n - 2),
      let a : Fin n := ⟨j.val, by omega⟩
      let b : Fin n := ⟨j.val + 1, by omega⟩
      let c : Fin n := ⟨j.val + 2, by omega⟩
      (x b - x a) * m a + 2 * (x c - x a) * m b + (x c - x b) * m c =
        6 * slopeGap x v j) :
    ∀ i : Fin n, |m i| ≤ 6 * maxGap hn x v := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun k => |m k|)
  have hmax (k : Fin n) : |m k| ≤ |m i| := by
    rw [← hi]
    exact Finset.le_sup' (fun k => |m k|) (Finset.mem_univ k)
  have hgap (j : Fin (n - 2)) :
      |slopeGap x v j| / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩) ≤
        maxGap hn x v := by
    unfold maxGap
    exact Finset.le_sup' (fun k : Fin (n - 2) =>
      |slopeGap x v k| / (x ⟨k.val + 2, by omega⟩ - x ⟨k.val, by omega⟩)) (Finset.mem_univ j)
  have hnonneg : 0 ≤ maxGap hn x v := by
    let j : Fin (n - 2) := ⟨0, by omega⟩
    exact (div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.monotone (by simp)))).trans (hgap j)
  suffices h : |m i| ≤ 6 * maxGap hn x v from fun k => (hmax k).trans h
  by_cases hzero : i.val = 0
  · have heq : i = ⟨0, by omega⟩ := Fin.ext hzero
    rw [heq, hfirst, abs_zero]
    positivity
  by_cases hend : i.val = n - 1
  · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext hend
    rw [heq, hlast, abs_zero]
    positivity
  let j : Fin (n - 2) := ⟨i.val - 1, by omega⟩
  let a : Fin n := ⟨j.val, by omega⟩
  let c : Fin n := ⟨j.val + 2, by omega⟩
  have hb : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
  have ha : 0 < x i - x a := sub_pos.mpr (hx (by change a.val < i.val; dsimp [a, j]; omega))
  have hc : 0 < x c - x i := sub_pos.mpr (hx (by change i.val < c.val; dsimp [c, j]; omega))
  have hw : 0 < x c - x a := by linarith
  have hr := hrow j
  dsimp only at hr
  rw [hb] at hr
  change (x i - x a) * m a + 2 * (x c - x a) * m i + (x c - x i) * m c =
    6 * slopeGap x v j at hr
  have hg : |slopeGap x v j| ≤ maxGap hn x v * (x c - x a) :=
    (div_le_iff₀ hw).mp (hgap j)
  have hmid : 2 * (x c - x a) * m i =
      6 * slopeGap x v j + -((x i - x a) * m a) + -((x c - x i) * m c) := by
    linarith
  have htwice : 0 ≤ 2 * (x c - x a) := by positivity
  have htriangle : 2 * (x c - x a) * |m i| ≤
      6 * |slopeGap x v j| + (x i - x a) * |m a| + (x c - x i) * |m c| := by
    calc
      _ = |2 * (x c - x a) * m i| := by rw [abs_mul, abs_of_nonneg htwice]
      _ ≤ |6 * slopeGap x v j| + |-((x i - x a) * m a)| + |-((x c - x i) * m c)| := by
        rw [hmid]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by
        simp only [abs_neg, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hc.le,
          abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
  apply (le_of_mul_le_mul_right ?_ hw)
  nlinarith only [htriangle, hg, mul_le_mul_of_nonneg_left (hmax a) ha.le,
    mul_le_mul_of_nonneg_left (hmax c) hc.le]

open Set

-- The derivatives computed on the closed cell agree with the global ones, including its endpoints.
private theorem cell_data {f : ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f I) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ 3)
    (hEq : EqOn f (fun y => P.eval y) (Icc a b)) :
    let m := iteratedDerivWithin 2 f I
    derivWithin f I b = (f b - f a) / (b - a) + (b - a) * (m a + 2 * m b) / 6 ∧
    derivWithin f I a = (f b - f a) / (b - a) - (b - a) * (2 * m a + m b) / 6 ∧
    ∀ y ∈ Icc a b, (b - a) * m y = (b - y) * m a + (y - a) * m b := by
  let A := P.coeff 0
  let B := P.coeff 1
  let C := P.coeff 2
  let D := P.coeff 3
  have hval : EqOn f (fun y => A + B * y + C * y ^ 2 + D * y ^ 3) (Icc a b) := by
    intro y hy
    rw [hEq hy]
    change P.eval y = _
    rw [P.eval_eq_sum_range' (n := 4) (by omega)]
    simp [Finset.sum_range_succ, A, B, C, D]
  have h1 (y : ℝ) :
      HasDerivAt (fun z => A + B * z + C * z ^ 2 + D * z ^ 3)
        (B + 2 * C * y + 3 * D * y ^ 2) y := by
    have he : B + 2 * C * y + 3 * D * y ^ 2 =
        0 + B * 1 + C * ((2 : ℕ) * y ^ (2 - 1)) + D * ((3 : ℕ) * y ^ (3 - 1)) := by
      norm_num
      ring
    rw [he]
    exact (((hasDerivAt_const y A).add ((hasDerivAt_id y).const_mul B)).add
      ((hasDerivAt_pow 2 y).const_mul C)).add ((hasDerivAt_pow 3 y).const_mul D)
  have h2 (y : ℝ) :
      HasDerivAt (fun z => B + (2 * C) * z + (3 * D) * z ^ 2) (2 * C + 6 * D * y) y := by
    have he : 2 * C + 6 * D * y =
        0 + 2 * C * 1 + 3 * D * ((2 : ℕ) * y ^ (2 - 1)) := by
      norm_num
      ring
    rw [he]
    exact ((hasDerivAt_const y B).add ((hasDerivAt_id y).const_mul (2 * C))).add
      ((hasDerivAt_pow 2 y).const_mul (3 * D))
  have hJ := uniqueDiffOn_Icc hab
  have hfirst (y : ℝ) (hy : y ∈ Icc a b) :
      derivWithin f (Icc a b) y = B + 2 * C * y + 3 * D * y ^ 2 := by
    rw [derivWithin_congr hval (hval hy)]
    exact (h1 y).hasDerivWithinAt.derivWithin (hJ y hy)
  have hfirstI (y : ℝ) (hy : y ∈ Icc a b) :
      derivWithin f I y = B + 2 * C * y + 3 * D * y ^ 2 := by
    rw [← derivWithin_subset hsub (hJ y hy) (hf.differentiableOn (by norm_num) y (hsub hy))]
    exact hfirst y hy
  have hsecondI (y : ℝ) (hy : y ∈ Icc a b) :
      iteratedDerivWithin 2 f I y = 2 * C + 6 * D * y := by
    have hrestrict : iteratedDerivWithin 2 f (Icc a b) y = iteratedDerivWithin 2 f I y := by
      simp only [iteratedDerivWithin, iteratedFDerivWithin_subset hsub hJ hI hf hy]
    rw [← hrestrict, show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ,
      iteratedDerivWithin_one, derivWithin_congr (fun z hz => hfirst z hz) (hfirst y hy)]
    exact (h2 y).hasDerivWithinAt.derivWithin (hJ y hy)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hwidth : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirstI b hb, hval ha, hval hb, hsecondI a ha, hsecondI b hb]
    field_simp [hwidth]
    ring
  · rw [hfirstI a ha, hval ha, hval hb, hsecondI a ha, hsecondI b hb]
    field_simp [hwidth]
    ring
  · intro y hy
    rw [hsecondI y hy, hsecondI a ha, hsecondI b hb]
    ring

private theorem spline_bound (n : ℕ) (hn : 3 ≤ n) (x v : Fin n → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hval : ∀ i, f (x i) = v i)
    (hf : ContDiffOn ℝ 2 f (Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)))
    (hpoly : ∀ (i : ℕ) (hi : i + 1 < n),
      ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧
        ∀ t ∈ Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩), f t = P.eval t)
    (hfirst : iteratedDerivWithin 2 f (Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
      (x ⟨0, by omega⟩) = 0)
    (hlast : iteratedDerivWithin 2 f (Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
      (x ⟨n - 1, by omega⟩) = 0) :
    ∀ t ∈ Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩),
      |iteratedDerivWithin 2 f (Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) t| ≤
        6 * maxGap hn x v := by
  let I := Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)
  let M := iteratedDerivWithin 2 f I
  let m : Fin n → ℝ := fun i => M (x i)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hx (by change 0 < n - 1; omega))
  have hsub (i : ℕ) (hi : i + 1 < n) :
      Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) ⊆ I :=
    Icc_subset_Icc (hx.monotone (by change 0 ≤ i; omega))
      (hx.monotone (by change i + 1 ≤ n - 1; omega))
  have hcells (i : ℕ) (hi : i + 1 < n) :
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i + 1, hi⟩
      derivWithin f I (x b) = (v b - v a) / (x b - x a) + (x b - x a) * (m a + 2 * m b) / 6 ∧
      derivWithin f I (x a) = (v b - v a) / (x b - x a) - (x b - x a) * (2 * m a + m b) / 6 ∧
      ∀ t ∈ Icc (x a) (x b),
        (x b - x a) * M t = (x b - t) * m a + (t - x a) * m b := by
    obtain ⟨P, hdegree, hagree⟩ := hpoly i hi
    simpa only [hval, m, M] using
      cell_data hI hf (hx (by change i < i + 1; omega)) (hsub i hi) hdegree hagree
  have hrows (j : Fin (n - 2)) :
      let a : Fin n := ⟨j.val, by omega⟩
      let b : Fin n := ⟨j.val + 1, by omega⟩
      let c : Fin n := ⟨j.val + 2, by omega⟩
      (x b - x a) * m a + 2 * (x c - x a) * m b + (x c - x b) * m c =
        6 * slopeGap x v j := by
    have hleft := (hcells j.val (by omega)).1
    have hright := (hcells (j.val + 1) (by omega)).2.1
    dsimp only [slopeGap]
    linear_combination 6 * (hright - hleft)
  have hknots := tridiagonal_bound hn x v m hx hfirst hlast hrows
  intro t ht
  have hcover (k : ℕ) (hk : k + 1 < n) (htop : t ≤ x ⟨k + 1, hk⟩) :
      ∃ (i : ℕ) (hi : i + 1 < n), t ∈ Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) := by
    induction k with
    | zero => exact ⟨0, hk, ht.1, htop⟩
    | succ k ih =>
      by_cases h : t ≤ x ⟨k + 1, by omega⟩
      · exact ih (by omega) h
      · exact ⟨k + 1, hk, (lt_of_not_ge h).le, htop⟩
  have hn' : n - 2 + 1 = n - 1 := by omega
  obtain ⟨i, hi, hit⟩ := hcover (n - 2) (by omega) (by
    have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hn'
    rw [heq]
    exact ht.2)
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi⟩
  have hwidth : 0 < x b - x a := sub_pos.mpr (hx (by change i < i + 1; omega))
  have hleft : 0 ≤ x b - t := sub_nonneg.mpr hit.2
  have hright : 0 ≤ t - x a := sub_nonneg.mpr hit.1
  have hlin := (hcells i hi).2.2 t hit
  change |M t| ≤ 6 * maxGap hn x v
  apply le_of_mul_le_mul_left ?_ hwidth
  calc
    (x b - x a) * |M t| = |(x b - x a) * M t| := by rw [abs_mul, abs_of_nonneg hwidth.le]
    _ = |(x b - t) * m a + (t - x a) * m b| := congrArg abs hlin
    _ ≤ (x b - t) * |m a| + (t - x a) * |m b| := by
      simpa only [abs_mul, abs_of_nonneg hleft, abs_of_nonneg hright] using
        (abs_add_le ((x b - t) * m a) ((t - x a) * m b))
    _ ≤ (x b - t) * (6 * maxGap hn x v) + (t - x a) * (6 * maxGap hn x v) :=
      add_le_add (mul_le_mul_of_nonneg_left (hknots a) hleft)
        (mul_le_mul_of_nonneg_left (hknots b) hright)
    _ = (x b - x a) * (6 * maxGap hn x v) := by ring

end OMA.S_mo_357402

theorem OMA.solution : type_of% @OMA.S_mo_357402.main := by
  intro n hn x v hx f hval hf hpoly hfirst hlast t ht
  exact OMA.S_mo_357402.spline_bound n hn x v hx f hval hf hpoly hfirst hlast t ht
