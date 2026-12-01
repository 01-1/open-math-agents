import OMAStatements.S_mo_476847

/-!
Proof. Take n = 2 and ℓ = 1. The displayed pair is p₀ = (3/4, 3/4), q₀ = (1/4, 1/4). In the
order 11, 10, 01, 00 the masses are (9, 3, 3, 1)/16 and (1, 3, 3, 9)/16, so the distance is 1.

The pair p = (5/8, 7/8), q = (1/8, 3/8) is feasible: both differences are 1/2. Its masses are
(35, 5, 21, 3)/64 and (3, 5, 21, 35)/64, so its distance is also 1. But p ≠ p₀.

So the displayed pair is not the unique feasible pair of least distance: either it is not a
minimizer, or it is not the only one.
-/

open OMA.S_mo_476847

theorem dist_two (p q : Fin 2 → ℝ) : distance p q =
    |p 0 * p 1 - q 0 * q 1| + |p 0 * (1 - p 1) - q 0 * (1 - q 1)| +
      (|(1 - p 0) * p 1 - (1 - q 0) * q 1| + |(1 - p 0) * (1 - p 1) - (1 - q 0) * (1 - q 1)|) := by
  unfold distance mass
  have e := Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool)
    (fun x : Fin 2 → Bool => |(∏ i, if x i = true then p i else 1 - p i) -
      ∏ i, if x i = true then q i else 1 - q i|)
    (fun y : Bool × Bool => |(if y.1 = true then p 0 else 1 - p 0) *
        (if y.2 = true then p 1 else 1 - p 1) -
      (if y.1 = true then q 0 else 1 - q 0) * (if y.2 = true then q 1 else 1 - q 1)|)
    (fun x => by simp [Fin.prod_univ_two])
  rw [e, Fintype.sum_prod_type]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_476847.main := by
  intro H
  have h := (H 2 (by decide) 1 ⟨by norm_num, by norm_num⟩).2 ![5 / 8, 7 / 8] ![1 / 8, 3 / 8]
    ⟨fun i => by fin_cases i <;> (simp; norm_num), by simp [Fin.sum_univ_two]; norm_num⟩
  have heq : distance (![5 / 8, 7 / 8] : Fin 2 → ℝ) ![1 / 8, 3 / 8] =
      distance (fun _ : Fin 2 => (1 : ℝ) / 2 + 1 / (2 * ((2 : ℕ) : ℝ)))
        (fun _ : Fin 2 => (1 : ℝ) / 2 - 1 / (2 * ((2 : ℕ) : ℝ))) := by
    rw [dist_two, dist_two]
    norm_num [abs_of_nonneg, abs_of_nonpos]
  have h0 := congrFun (h.2 heq).1 0
  norm_num at h0
