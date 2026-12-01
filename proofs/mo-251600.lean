import OMAStatements.S_mo_251600

open OMA.S_mo_251600
open Set Metric Geometry Topology

section CubeSimplex

private noncomputable def bary (n : ℕ) : Fin (n + 1) → ℝ :=
  fun _ => 1 / (n + 1 : ℝ)

private lemma sum_bary (n : ℕ) : ∑ k : Fin (n + 1), bary n k = 1 := by
  simp [bary]
  field_simp

private def liftZeroSum {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (- ∑ i : Fin n, x i) x

private lemma sum_liftZeroSum {n : ℕ} (x : Fin n → ℝ) : ∑ k : Fin (n + 1), liftZeroSum x k = 0 := by
  simp [liftZeroSum, Fin.sum_univ_succ]

private lemma liftZeroSum_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    liftZeroSum (c • x) = c • liftZeroSum x := by
  ext k
  refine Fin.cases ?_ ?_ k <;> simp [liftZeroSum, Finset.mul_sum]

private lemma liftZeroSum_zero {n : ℕ} : liftZeroSum (0 : Fin n → ℝ) = 0 := by
  ext k
  refine Fin.cases ?_ ?_ k <;> simp [liftZeroSum]

private lemma liftZeroSum_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    liftZeroSum x ≠ 0 := by
  intro h
  apply hx
  ext i
  have hi := congrFun h i.succ
  simpa [liftZeroSum] using hi

private lemma continuous_liftZeroSum {n : ℕ} : Continuous (liftZeroSum (n := n)) := by
  rw [continuous_pi_iff]
  intro k
  refine Fin.cases ?_ ?_ k
  · exact (continuous_finsetSum _ fun i _ => continuous_apply i).neg
  · intro i
    exact continuous_apply i

private lemma liftZeroSum_proj_eq {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∑ k, u k = 0) :
    liftZeroSum (fun i : Fin n => u i.succ) = u := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [liftZeroSum]
    rw [Fin.sum_univ_succ] at hu
    linarith
  · intro i
    simp [liftZeroSum]

private noncomputable def maxNegScaled {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => -((n + 1 : ℝ) * u k))

private lemma le_maxNegScaled {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    -((n + 1 : ℝ) * u k) ≤ maxNegScaled u :=
  Finset.le_sup' (fun k => -((n + 1 : ℝ) * u k)) (Finset.mem_univ k)

private lemma maxNegScaled_le {n : ℕ} {u : Fin (n + 1) → ℝ} {c : ℝ}
    (hc : ∀ k, -((n + 1 : ℝ) * u k) ≤ c) : maxNegScaled u ≤ c :=
  Finset.sup'_le _ _ fun k _ => hc k

private lemma maxNegScaled_nonneg_of_sum_eq_zero {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∑ k, u k = 0) : 0 ≤ maxNegScaled u := by
  by_contra! h
  have hpos : ∀ k, 0 < u k := by
    intro k
    have hk := (le_maxNegScaled u k).trans_lt h
    nlinarith [show (0 : ℝ) < n + 1 by positivity]
  have hsum : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty
  linarith

private lemma maxNegScaled_pos_of_sum_eq_zero_ne_zero {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∑ k, u k = 0) (hne : u ≠ 0) : 0 < maxNegScaled u := by
  refine lt_of_le_of_ne (maxNegScaled_nonneg_of_sum_eq_zero hu) ?_
  intro h0
  apply hne
  have hnonneg : ∀ k, 0 ≤ u k := by
    intro k
    have hk := le_maxNegScaled u k
    rw [← h0] at hk
    nlinarith [show (0 : ℝ) < n + 1 by positivity]
  ext k
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hu k (Finset.mem_univ k)

private lemma maxNegScaled_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin (n + 1) → ℝ) :
    maxNegScaled (c • u) = c * maxNegScaled u := by
  apply le_antisymm
  · refine maxNegScaled_le fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [le_maxNegScaled u k]
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k => -((n + 1 : ℝ) * u k))
    change maxNegScaled u = -((n + 1 : ℝ) * u k) at hk
    rw [hk]
    have hk' := le_maxNegScaled (c • u) k
    simp only [Pi.smul_apply, smul_eq_mul] at hk'
    linarith

private lemma continuous_finset_sup' {ι α : Type*} (s : Finset ι) (hs : s.Nonempty)
    [TopologicalSpace α] (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => s.sup' hne (fun i => f i x)) :=
        ih hne fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sup'_insert hne] using h1.max h2

private lemma continuous_maxNegScaled {n : ℕ} : Continuous (maxNegScaled (n := n)) :=
  continuous_finset_sup' Finset.univ Finset.univ_nonempty _ fun k _ =>
    continuous_const.mul (continuous_apply k) |>.neg

private lemma norm_liftZeroSum_le_maxNegScaled {n : ℕ} (x : Fin n → ℝ) :
    ‖liftZeroSum x‖ ≤ maxNegScaled (liftZeroSum x) := by
  have hsum := sum_liftZeroSum x
  have hnn := maxNegScaled_nonneg_of_sum_eq_zero hsum
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro k
  have hlow : - liftZeroSum x k ≤ maxNegScaled (liftZeroSum x) / (n + 1 : ℝ) := by
    have hk := le_maxNegScaled (liftZeroSum x) k
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlow_le : maxNegScaled (liftZeroSum x) / (n + 1 : ℝ) ≤ maxNegScaled (liftZeroSum x) :=
    div_le_self hnn (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hupp : liftZeroSum x k ≤ (n : ℝ) * (maxNegScaled (liftZeroSum x) / (n + 1 : ℝ)) := by
    have heq : liftZeroSum x k = - ∑ j ∈ Finset.univ.erase k, liftZeroSum x j := by
      have hadd := Finset.add_sum_erase Finset.univ (liftZeroSum x) (Finset.mem_univ k)
      linarith
    rw [heq, ← Finset.sum_neg_distrib]
    calc ∑ j ∈ Finset.univ.erase k, (- liftZeroSum x j)
        ≤ ∑ _j ∈ Finset.univ.erase k, (maxNegScaled (liftZeroSum x) / (n + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := le_maxNegScaled (liftZeroSum x) j
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = (n : ℝ) * (maxNegScaled (liftZeroSum x) / (n + 1 : ℝ)) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hupp_le : (n : ℝ) * (maxNegScaled (liftZeroSum x) / (n + 1 : ℝ)) ≤
      maxNegScaled (liftZeroSum x) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma norm_le_norm_liftZeroSum {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ ‖liftZeroSum x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  calc ‖x i‖ = ‖liftZeroSum x i.succ‖ := by simp [liftZeroSum]
    _ ≤ ‖liftZeroSum x‖ := norm_le_pi_norm (liftZeroSum x) i.succ

private lemma norm_le_maxNegScaled_liftZeroSum {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ maxNegScaled (liftZeroSum x) :=
  (norm_le_norm_liftZeroSum x).trans (norm_liftZeroSum_le_maxNegScaled x)

private lemma maxNegScaled_le_of_sum_eq_zero {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∑ k, u k = 0) :
    maxNegScaled u ≤ (n + 1 : ℝ) * (n + 1 : ℝ) * ‖fun i : Fin n => u i.succ‖ := by
  set x : Fin n → ℝ := fun i => u i.succ
  refine maxNegScaled_le fun k => ?_
  have hk_abs : |u k| ≤ (n + 1 : ℝ) * ‖x‖ := by
    refine Fin.cases ?_ ?_ k
    · have h0 : u 0 = - ∑ i : Fin n, u i.succ := by
        rw [Fin.sum_univ_succ] at hu
        linarith
      rw [h0, abs_neg]
      calc |∑ i : Fin n, u i.succ| ≤ ∑ i : Fin n, |u i.succ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        _ = (n : ℝ) * ‖x‖ := by simp
        _ ≤ (n + 1 : ℝ) * ‖x‖ := by nlinarith [norm_nonneg x]
    · intro i
      calc |u i.succ| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        _ ≤ (n + 1 : ℝ) * ‖x‖ := by nlinarith [norm_nonneg x, show (0 : ℝ) ≤ n by positivity]
  have h1 : -(u k) ≤ |u k| := neg_le_abs (u k)
  calc -((n + 1 : ℝ) * u k) = (n + 1 : ℝ) * (- u k) := by ring
    _ ≤ (n + 1 : ℝ) * |u k| := by gcongr
    _ ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) * ‖x‖) := by gcongr
    _ = (n + 1 : ℝ) * (n + 1 : ℝ) * ‖x‖ := by ring

private noncomputable def cubeToSimplex (n : ℕ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  if x = 0 then bary n else bary n + (‖x‖ / maxNegScaled (liftZeroSum x)) • liftZeroSum x

private noncomputable def projCoords {n : ℕ} (w : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => w i.succ - 1 / (n + 1 : ℝ)

private noncomputable def simplexToCube (n : ℕ) (w : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  if projCoords w = 0 then 0 else (maxNegScaled (w - bary n) / ‖projCoords w‖) • projCoords w

private lemma sum_cubeToSimplex (n : ℕ) (x : Fin n → ℝ) :
    ∑ k, cubeToSimplex n x k = 1 := by
  unfold cubeToSimplex
  split_ifs
  · exact sum_bary n
  · simp [Finset.sum_add_distrib, sum_bary, ← Finset.mul_sum, sum_liftZeroSum]

private lemma simplexToCube_cubeToSimplex (n : ℕ) (x : Fin n → ℝ) :
    simplexToCube n (cubeToSimplex n x) = x := by
  by_cases hx : x = 0
  · subst hx
    have hp : projCoords (bary n) = 0 := by ext i; simp [projCoords, bary]
    simp [cubeToSimplex, simplexToCube, hp]
  · have hMpos : 0 < maxNegScaled (liftZeroSum x) :=
      maxNegScaled_pos_of_sum_eq_zero_ne_zero (sum_liftZeroSum x) (liftZeroSum_ne_zero hx)
    have hnormpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℝ := ‖x‖ / maxNegScaled (liftZeroSum x)
    have hcpos : 0 < c := div_pos hnormpos hMpos
    have hproj : projCoords (cubeToSimplex n x) = c • x := by
      ext i
      simp [cubeToSimplex, hx, projCoords, bary, liftZeroSum, c]
    have hproj_ne : projCoords (cubeToSimplex n x) ≠ 0 := by
      rw [hproj]
      exact smul_ne_zero hcpos.ne' hx
    have hsub : cubeToSimplex n x - bary n = c • liftZeroSum x := by
      simp [cubeToSimplex, hx, c]
    have hM : maxNegScaled (cubeToSimplex n x - bary n) = ‖x‖ := by
      rw [hsub, maxNegScaled_smul hcpos.le, show c * maxNegScaled (liftZeroSum x) = ‖x‖ by
        dsimp [c]; field_simp]
    have hnorm : ‖projCoords (cubeToSimplex n x)‖ = c * ‖x‖ := by
      rw [hproj, norm_smul, Real.norm_of_nonneg hcpos.le]
    rw [simplexToCube, if_neg hproj_ne, hM, hnorm, hproj, smul_smul,
      show ‖x‖ / (c * ‖x‖) * c = 1 by field_simp [hcpos.ne', hnormpos.ne'], one_smul]

private lemma cubeToSimplex_simplexToCube {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) :
    cubeToSimplex n (simplexToCube n w) = w := by
  have hsum_sub : ∑ k, (w - bary n) k = 0 := by
    simp [sum_bary, hw]
  have hproj_lift : liftZeroSum (projCoords w) = w - bary n := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp only [liftZeroSum, Fin.cons_zero, Pi.sub_apply, bary, one_div]
      rw [Fin.sum_univ_succ] at hsum_sub
      simp only [Pi.sub_apply, bary, one_div, projCoords] at hsum_sub ⊢
      linarith
    · intro i
      simp [liftZeroSum, projCoords, bary]
  by_cases hproj : projCoords w = 0
  · simp only [simplexToCube, if_pos hproj, cubeToSimplex, ↓reduceIte]
    have hwsub : w - bary n = 0 := by
      rw [← hproj_lift, hproj, liftZeroSum_zero]
    exact (sub_eq_zero.mp hwsub).symm
  · have hMpos : 0 < maxNegScaled (w - bary n) :=
      maxNegScaled_pos_of_sum_eq_zero_ne_zero hsum_sub (by
        rw [← hproj_lift]; exact liftZeroSum_ne_zero hproj)
    have hnormpos : 0 < ‖projCoords w‖ := norm_pos_iff.mpr hproj
    set d : ℝ := maxNegScaled (w - bary n) / ‖projCoords w‖
    have hdpos : 0 < d := div_pos hMpos hnormpos
    have hgx : simplexToCube n w = d • projCoords w := by
      simp [simplexToCube, hproj, d]
    have hgx_ne : simplexToCube n w ≠ 0 := by
      rw [hgx]
      exact smul_ne_zero hdpos.ne' hproj
    have hnorm_gx : ‖simplexToCube n w‖ = maxNegScaled (w - bary n) := by
      rw [hgx, norm_smul, Real.norm_of_nonneg hdpos.le]
      dsimp [d]; field_simp [hnormpos.ne']
    have hM_gx : maxNegScaled (liftZeroSum (simplexToCube n w)) =
        d * maxNegScaled (w - bary n) := by
      rw [hgx, liftZeroSum_smul, hproj_lift, maxNegScaled_smul hdpos.le]
    rw [cubeToSimplex, if_neg hgx_ne, hnorm_gx, hM_gx, hgx, liftZeroSum_smul, hproj_lift,
      smul_smul, show maxNegScaled (w - bary n) / (d * maxNegScaled (w - bary n)) * d = 1 by
        field_simp [hMpos.ne', hdpos.ne'], one_smul]
    abel

private lemma cubeToSimplex_nonneg_iff (n : ℕ) (x : Fin n → ℝ) :
    (∀ k, 0 ≤ cubeToSimplex n x k) ↔ x ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right]
  by_cases hx : x = 0
  · subst hx
    simp [cubeToSimplex, bary]
    positivity
  · have hMpos : 0 < maxNegScaled (liftZeroSum x) :=
      maxNegScaled_pos_of_sum_eq_zero_ne_zero (sum_liftZeroSum x) (liftZeroSum_ne_zero hx)
    simp only [cubeToSimplex, if_neg hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bary]
    constructor
    · intro h
      by_contra! hgt
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k => -((n + 1 : ℝ) * liftZeroSum x k))
      change maxNegScaled (liftZeroSum x) = -((n + 1 : ℝ) * liftZeroSum x k) at hk
      specialize h k
      have hk_neg : -((n + 1 : ℝ) * liftZeroSum x k) = maxNegScaled (liftZeroSum x) := hk.symm
      have h1 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) ≥ 0 :=
        mul_nonneg (by positivity) h
      have h2 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) =
          1 - ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k)) / maxNegScaled (liftZeroSum x) := by
        field_simp; ring
      rw [h2, hk_neg, mul_div_cancel_right₀ _ hMpos.ne'] at h1
      linarith
    · intro hle k
      have hk := le_maxNegScaled (liftZeroSum x) k
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [← mul_nonneg_iff_of_pos_left hpos]
      have h2 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) =
          1 - ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k)) / maxNegScaled (liftZeroSum x) := by
        field_simp; ring
      rw [h2, sub_nonneg, div_le_one hMpos]
      calc ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k))
          ≤ ‖x‖ * maxNegScaled (liftZeroSum x) := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ ≤ 1 * maxNegScaled (liftZeroSum x) := mul_le_mul_of_nonneg_right hle hMpos.le
        _ = maxNegScaled (liftZeroSum x) := one_mul _

private lemma cubeToSimplex_pos_iff (n : ℕ) (x : Fin n → ℝ) :
    (∀ k, 0 < cubeToSimplex n x k) ↔ x ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [mem_ball, dist_zero_right]
  by_cases hx : x = 0
  · subst hx
    simp [cubeToSimplex, bary]
    positivity
  · have hMpos : 0 < maxNegScaled (liftZeroSum x) :=
      maxNegScaled_pos_of_sum_eq_zero_ne_zero (sum_liftZeroSum x) (liftZeroSum_ne_zero hx)
    simp only [cubeToSimplex, if_neg hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bary]
    constructor
    · intro h
      by_contra! hge
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k => -((n + 1 : ℝ) * liftZeroSum x k))
      change maxNegScaled (liftZeroSum x) = -((n + 1 : ℝ) * liftZeroSum x k) at hk
      specialize h k
      have hk_neg : -((n + 1 : ℝ) * liftZeroSum x k) = maxNegScaled (liftZeroSum x) := hk.symm
      have h1 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) > 0 :=
        mul_pos (by positivity) h
      have h2 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) =
          1 - ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k)) / maxNegScaled (liftZeroSum x) := by
        field_simp; ring
      rw [h2, hk_neg, mul_div_cancel_right₀ _ hMpos.ne'] at h1
      linarith
    · intro hlt k
      have hk := le_maxNegScaled (liftZeroSum x) k
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [← mul_pos_iff_of_pos_left hpos]
      have h2 : (n + 1 : ℝ) * (1 / (n + 1 : ℝ) +
          ‖x‖ / maxNegScaled (liftZeroSum x) * liftZeroSum x k) =
          1 - ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k)) / maxNegScaled (liftZeroSum x) := by
        field_simp; ring
      rw [h2, sub_pos, div_lt_one hMpos]
      calc ‖x‖ * (-((n + 1 : ℝ) * liftZeroSum x k))
          ≤ ‖x‖ * maxNegScaled (liftZeroSum x) := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ < 1 * maxNegScaled (liftZeroSum x) := mul_lt_mul_of_pos_right hlt hMpos
        _ = maxNegScaled (liftZeroSum x) := one_mul _

private lemma continuous_cubeToSimplex (n : ℕ) : Continuous (cubeToSimplex n) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hε
    · have hMpos : 0 < maxNegScaled (liftZeroSum y) :=
        maxNegScaled_pos_of_sum_eq_zero_ne_zero (sum_liftZeroSum y) (liftZeroSum_ne_zero hy0)
      have hsub : cubeToSimplex n y - cubeToSimplex n 0 =
          (‖y‖ / maxNegScaled (liftZeroSum y)) • liftZeroSum y := by
        simp [cubeToSimplex, hy0]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hMpos.le)]
      calc (‖y‖ / maxNegScaled (liftZeroSum y)) * ‖liftZeroSum y‖
          ≤ (‖y‖ / maxNegScaled (liftZeroSum y)) * maxNegScaled (liftZeroSum y) := by
            gcongr; exact norm_liftZeroSum_le_maxNegScaled y
        _ = ‖y‖ := div_mul_cancel₀ _ hMpos.ne'
        _ < ε := hy
  · have hMpos : 0 < maxNegScaled (liftZeroSum x) :=
      maxNegScaled_pos_of_sum_eq_zero_ne_zero (sum_liftZeroSum x) (liftZeroSum_ne_zero hx)
    have hcont : ContinuousAt (fun y => bary n +
        (‖y‖ / maxNegScaled (liftZeroSum y)) • liftZeroSum y) x :=
      continuousAt_const.add <|
        (continuous_norm.continuousAt.div
          (continuous_maxNegScaled.comp continuous_liftZeroSum).continuousAt hMpos.ne').smul
          continuous_liftZeroSum.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [cubeToSimplex, hy]

private lemma continuousOn_simplexToCube (n : ℕ) :
    ContinuousOn (simplexToCube n) {w : Fin (n + 1) → ℝ | ∑ k, w k = 1} := by
  intro w hw
  have hsum_sub : ∑ k, (w - bary n) k = 0 := by
    simp only [mem_ofPred_eq] at hw
    simp [sum_bary, hw]
  have hproj_cont : Continuous (projCoords (n := n)) :=
    continuous_pi fun i => (continuous_apply i.succ).sub continuous_const
  by_cases hproj : projCoords w = 0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hCpos : (0 : ℝ) < (n + 1 : ℝ) * (n + 1 : ℝ) := by positivity
    refine ⟨ε / ((n + 1 : ℝ) * (n + 1 : ℝ)), div_pos hε hCpos, fun u hu hdu => ?_⟩
    have hsum_u : ∑ k, (u - bary n) k = 0 := by
      simp only [mem_ofPred_eq] at hu
      simp [sum_bary, hu]
    have hgw : simplexToCube n w = 0 := by simp [simplexToCube, hproj]
    rw [hgw, dist_zero_right]
    by_cases hpu : projCoords u = 0
    · simpa [simplexToCube, hpu] using hε
    · have hnorm_pu : 0 < ‖projCoords u‖ := norm_pos_iff.mpr hpu
      have hMnn : 0 ≤ maxNegScaled (u - bary n) := maxNegScaled_nonneg_of_sum_eq_zero hsum_u
      have hnorm_gu : ‖simplexToCube n u‖ = maxNegScaled (u - bary n) := by
        simp [simplexToCube, hpu, norm_smul, Real.norm_of_nonneg (div_nonneg hMnn hnorm_pu.le),
          div_mul_cancel₀ _ hnorm_pu.ne']
      have hproj_le : ‖projCoords u‖ ≤ ‖u - w‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        have hwi : w i.succ = 1 / (n + 1 : ℝ) := by
          have := congrFun hproj i
          simp only [projCoords, Pi.zero_apply] at this
          linarith
        calc ‖projCoords u i‖ = ‖u i.succ - w i.succ‖ := by simp [projCoords, hwi]
          _ ≤ ‖u - w‖ := norm_le_pi_norm (u - w) i.succ
      rw [hnorm_gu]
      calc maxNegScaled (u - bary n)
          ≤ (n + 1 : ℝ) * (n + 1 : ℝ) * ‖fun i : Fin n => (u - bary n) i.succ‖ :=
            maxNegScaled_le_of_sum_eq_zero hsum_u
        _ = (n + 1 : ℝ) * (n + 1 : ℝ) * ‖projCoords u‖ := rfl
        _ ≤ (n + 1 : ℝ) * (n + 1 : ℝ) * ‖u - w‖ := by gcongr
        _ < (n + 1 : ℝ) * (n + 1 : ℝ) * (ε / ((n + 1 : ℝ) * (n + 1 : ℝ))) := by
            gcongr; simpa [dist_eq_norm] using hdu
        _ = ε := mul_div_cancel₀ _ hCpos.ne'
  · have hnorm_pos : 0 < ‖projCoords w‖ := norm_pos_iff.mpr hproj
    have hcont : ContinuousAt (fun u =>
        (maxNegScaled (u - bary n) / ‖projCoords u‖) • projCoords u) w :=
      ((continuous_maxNegScaled.comp (continuous_id.sub continuous_const)).continuousAt.div
        (continuous_norm.comp hproj_cont).continuousAt hnorm_pos.ne').smul hproj_cont.continuousAt
    refine ContinuousAt.continuousWithinAt (hcont.congr ?_)
    filter_upwards [hproj_cont.isOpen_preimage _ isOpen_ne |>.mem_nhds hproj] with u hu
    rw [simplexToCube, if_neg hu]

end CubeSimplex

section SimplexGeom

private noncomputable def clampBall (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 / max 1 ‖x‖) • x

private lemma clampBall_mem_closedBall (n : ℕ) (x : Fin n → ℝ) :
    clampBall n x ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right]
  unfold clampBall
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
  simp

private lemma clampBall_eq_self {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    clampBall n x = x := by
  rw [mem_closedBall, dist_zero_right] at hx
  simp [clampBall, max_eq_left hx]

private lemma continuous_clampBall (n : ℕ) : Continuous (clampBall n) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun x => by
    linarith [le_max_left (1 : ℝ) ‖x‖]).smul continuous_id

private noncomputable def faceVerts {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Fin (n + 1) → (Fin D → ℝ) :=
  fun k => (f.1.equivFin.symm (finCongr f.2.2.symm k) : Fin D → ℝ)

private lemma faceVerts_mem {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) (k : Fin (n + 1)) : faceVerts f k ∈ f.1 :=
  (f.1.equivFin.symm (finCongr f.2.2.symm k)).2

private lemma range_faceVerts {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Set.range (faceVerts f) = (f.1 : Set (Fin D → ℝ)) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe, faceVerts]
  constructor
  · rintro ⟨k, rfl⟩
    exact (f.1.equivFin.symm _).2
  · intro hx
    refine ⟨finCongr f.2.2 (f.1.equivFin ⟨x, hx⟩), ?_⟩
    simp

private lemma affineIndependent_faceVerts {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : AffineIndependent ℝ (faceVerts f) := by
  let e : Fin (n + 1) ≃ f.1 := (finCongr f.2.2.symm).trans f.1.equivFin.symm
  exact (K.indep f.2.1).comp_embedding e.toEmbedding

private abbrev faceSpan {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : AffineSubspace ℝ (Fin D → ℝ) :=
  affineSpan ℝ (f.1 : Set (Fin D → ℝ))

private instance faceSpan_nonempty {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Nonempty (faceSpan f) :=
  ⟨⟨faceVerts f 0, subset_affineSpan ℝ _ (faceVerts_mem f 0)⟩⟩

private noncomputable def faceShift {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : faceSpan f ≃ᵃⁱ[ℝ] (faceSpan f).direction :=
  (AffineIsometryEquiv.vaddConst ℝ
    ⟨faceVerts f 0, subset_affineSpan ℝ _ (faceVerts_mem f 0)⟩).symm

private noncomputable def faceBasis {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : AffineBasis (Fin (n + 1)) ℝ (faceSpan f).direction where
  toFun k := faceShift f ⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩
  ind' := by
    have h1 : AffineIndependent ℝ (fun k : Fin (n + 1) =>
        (⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩ : faceSpan f)) :=
      AffineIndependent.of_comp (faceSpan f).subtype (affineIndependent_faceVerts f)
    exact ((faceShift f).toAffineEquiv.affineIndependent_iff).mpr h1
  tot' := by
    let : Nonempty (f.1 : Set (Fin D → ℝ)) := ⟨⟨faceVerts f 0, faceVerts_mem f 0⟩⟩
    have hrange : Set.range (fun k : Fin (n + 1) =>
        (⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩ : faceSpan f)) =
        ((↑) ⁻¹' (f.1 : Set (Fin D → ℝ)) : Set (faceSpan f)) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_range, Set.mem_preimage, Finset.mem_coe]
      constructor
      · rintro ⟨k, hk⟩
        have hkx : faceVerts f k = x := congrArg Subtype.val hk
        rw [← hkx]
        exact faceVerts_mem f k
      · intro hxf
        obtain ⟨k, hk⟩ := (range_faceVerts f).superset hxf
        exact ⟨k, Subtype.ext hk⟩
    have hspan : affineSpan ℝ (Set.range (fun k : Fin (n + 1) =>
        (⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩ : faceSpan f))) = ⊤ := by
      rw [hrange]
      exact affineSpan_coe_preimage_eq_top (f.1 : Set (Fin D → ℝ))
    have hmap : Set.range (fun k => faceShift f
        ⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩) =
        ((faceShift f).toAffineEquiv.toAffineMap) '' Set.range (fun k : Fin (n + 1) =>
          (⟨faceVerts f k, subset_affineSpan ℝ _ (faceVerts_mem f k)⟩ : faceSpan f)) := by
      rw [← Set.range_comp]; rfl
    rw [hmap, ← AffineSubspace.map_span, hspan, eq_top_iff]
    rintro x _
    exact ⟨(faceShift f).symm x, trivial, (faceShift f).apply_symm_apply x⟩

private noncomputable def simplexMap {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) (w : Fin (n + 1) → ℝ) : Fin D → ℝ :=
  ∑ k, w k • faceVerts f k

private lemma continuous_simplexMap {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Continuous (simplexMap f) :=
  continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const

private lemma simplexMap_eq_affineCombination {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) :
    simplexMap f w = Finset.univ.affineCombination ℝ (faceVerts f) w := by
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
  rfl

private lemma simplexMap_injOn {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Set.InjOn (simplexMap f) {w : Fin (n + 1) → ℝ | ∑ k, w k = 1} := by
  intro w₁ hw₁ w₂ hw₂ he
  simp only [mem_ofPred_eq] at hw₁ hw₂
  rw [simplexMap_eq_affineCombination f hw₁, simplexMap_eq_affineCombination f hw₂] at he
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (faceVerts f)).mp
    (affineIndependent_faceVerts f) w₁ w₂ hw₁ hw₂ he

private lemma simplexMap_mem_faceSpan {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) :
    simplexMap f w ∈ faceSpan f := by
  rw [simplexMap_eq_affineCombination f hw]
  exact affineSpan_mono ℝ (by rw [range_faceVerts]) (affineCombination_mem_affineSpan hw (faceVerts f))

private lemma faceBasis_coord_simplexMap {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) (k : Fin (n + 1)) :
    (faceBasis f).coord k (faceShift f ⟨simplexMap f w, simplexMap_mem_faceSpan f hw⟩) = w k := by
  have h1 : (⟨simplexMap f w, simplexMap_mem_faceSpan f hw⟩ : faceSpan f) =
      Finset.univ.affineCombination ℝ
        (fun j : Fin (n + 1) => ⟨faceVerts f j, subset_affineSpan ℝ _ (faceVerts_mem f j)⟩) w := by
    apply Subtype.ext
    change simplexMap f w = (faceSpan f).subtype
      (Finset.univ.affineCombination ℝ
        (fun j : Fin (n + 1) => ⟨faceVerts f j, subset_affineSpan ℝ _ (faceVerts_mem f j)⟩) w)
    rw [Finset.univ.map_affineCombination _ w hw (faceSpan f).subtype]
    exact simplexMap_eq_affineCombination f hw
  have h2 : faceShift f ⟨simplexMap f w, simplexMap_mem_faceSpan f hw⟩ =
      Finset.univ.affineCombination ℝ (faceBasis f) w := by
    rw [h1]
    exact Finset.univ.map_affineCombination _ w hw (faceShift f).toAffineEquiv.toAffineMap
  rw [h2, (faceBasis f).coord_apply_combination_of_mem (Finset.mem_univ k) hw]

private lemma simplexMap_faceBasis_coord {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) (x : faceSpan f) :
    simplexMap f (fun k => (faceBasis f).coord k (faceShift f x)) = (x : Fin D → ℝ) := by
  have hsum : ∑ k, (faceBasis f).coord k (faceShift f x) = 1 :=
    (faceBasis f).sum_coord_apply_eq_one _
  have h1 : faceShift f x =
      Finset.univ.affineCombination ℝ (faceBasis f) (fun k => (faceBasis f).coord k (faceShift f x)) :=
    ((faceBasis f).affineCombination_coord_eq_self (faceShift f x)).symm
  have h2 : x = Finset.univ.affineCombination ℝ
      (fun j : Fin (n + 1) => ⟨faceVerts f j, subset_affineSpan ℝ _ (faceVerts_mem f j)⟩)
      (fun k => (faceBasis f).coord k (faceShift f x)) := by
    apply (faceShift f).injective
    change faceShift f x = (faceShift f).toAffineEquiv.toAffineMap
      (Finset.univ.affineCombination ℝ
        (fun j : Fin (n + 1) => ⟨faceVerts f j, subset_affineSpan ℝ _ (faceVerts_mem f j)⟩)
        (fun k => (faceBasis f).coord k (faceShift f x)))
    rw [Finset.univ.map_affineCombination _ _ hsum (faceShift f).toAffineEquiv.toAffineMap]
    exact h1
  rw [simplexMap_eq_affineCombination f hsum]
  conv_rhs =>
    change (faceSpan f).subtype x
    rw [h2, Finset.univ.map_affineCombination _ _ hsum (faceSpan f).subtype]
  rfl

private lemma simplexMap_mem_convexHull_iff {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) :
    simplexMap f w ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ)) ↔ ∀ k, 0 ≤ w k := by
  constructor
  · intro hx
    rw [← range_faceVerts f, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w', hw'0, hw'1, heq⟩ := hx
    let w'' : Fin (n + 1) → ℝ := fun k => if k ∈ s then w' k else 0
    have hw''1 : ∑ k, w'' k = 1 := by
      simpa [w'', Finset.sum_ite_mem] using hw'1
    have heq' : Finset.univ.affineCombination ℝ (faceVerts f) w'' =
        Finset.univ.affineCombination ℝ (faceVerts f) w := by
      rw [← simplexMap_eq_affineCombination f hw, heq.symm]
      symm
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw''1,
        s.affineCombination_eq_linear_combination _ _ hw'1]
      simp [w'', Finset.sum_ite_mem]
    have hweq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (faceVerts f)).mp
      (affineIndependent_faceVerts f) w'' w hw''1 hw heq'
    intro k
    rw [← hweq]
    dsimp [w'']
    split_ifs with hk
    · exact hw'0 k hk
    · exact le_rfl
  · intro hnn
    rw [simplexMap_eq_affineCombination f hw, ← range_faceVerts f]
    exact affineCombination_mem_convexHull (fun k _ => hnn k) hw

private lemma exists_weights_of_mem_convexHull {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {x : Fin D → ℝ} (hx : x ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ))) :
    ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ simplexMap f w = x := by
  have hxS : x ∈ faceSpan f := convexHull_subset_affineSpan (f.1 : Set (Fin D → ℝ)) hx
  refine ⟨fun k => (faceBasis f).coord k (faceShift f ⟨x, hxS⟩), ?_,
    (faceBasis f).sum_coord_apply_eq_one _, simplexMap_faceBasis_coord f ⟨x, hxS⟩⟩
  rw [← simplexMap_mem_convexHull_iff f ((faceBasis f).sum_coord_apply_eq_one _),
    simplexMap_faceBasis_coord f ⟨x, hxS⟩]
  exact hx

private lemma simplexMap_mem_intrinsicInterior_iff {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) {w : Fin (n + 1) → ℝ} (hw : ∑ k, w k = 1) :
    simplexMap f w ∈ intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))) ↔ ∀ k, 0 < w k := by
  have hspan_eq : affineSpan ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))) = faceSpan f :=
    affineSpan_convexHull (f.1 : Set (Fin D → ℝ))
  let e_span : affineSpan ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))) ≃ₜ faceSpan f :=
    Homeomorph.setCongr (congrArg SetLike.coe hspan_eq)
  let h_tot : affineSpan ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))) ≃ₜ (faceSpan f).direction :=
    e_span.trans (faceShift f).toHomeomorph
  have h_pre : ((↑) ⁻¹' convexHull ℝ (f.1 : Set (Fin D → ℝ)) :
      Set (affineSpan ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))))) =
      h_tot ⁻¹' convexHull ℝ (Set.range (faceBasis f)) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, h_tot, Homeomorph.trans_apply, e_span]
    change y ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ)) ↔
      faceShift f ⟨y, hspan_eq ▸ hy⟩ ∈ convexHull ℝ (Set.range (faceBasis f))
    rw [(faceBasis f).convexHull_eq_nonneg_coord]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hyc k
      obtain ⟨w', hw'0, hw'1, rfl⟩ := exists_weights_of_mem_convexHull f hyc
      rw [faceBasis_coord_simplexMap f hw'1 k]
      exact hw'0 k
    · intro hk
      have hsum := (faceBasis f).sum_coord_apply_eq_one (faceShift f ⟨y, hspan_eq ▸ hy⟩)
      have hy_eq : y = simplexMap f (fun k => (faceBasis f).coord k (faceShift f ⟨y, hspan_eq ▸ hy⟩)) :=
        (simplexMap_faceBasis_coord f ⟨y, hspan_eq ▸ hy⟩).symm
      rw [hy_eq, simplexMap_mem_convexHull_iff f hsum]
      exact hk
  rw [mem_intrinsicInterior, h_pre, ← h_tot.preimage_interior,
    (faceBasis f).interior_convexHull]
  constructor
  · rintro ⟨y, hy, hyx⟩ k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h_tot, Homeomorph.trans_apply, e_span] at hy
    have hy_eq : (⟨y.1, hspan_eq ▸ y.2⟩ : faceSpan f) =
        ⟨simplexMap f w, simplexMap_mem_faceSpan f hw⟩ := Subtype.ext hyx
    rw [← faceBasis_coord_simplexMap f hw k, ← hy_eq]
    exact hy k
  · intro hk
    refine ⟨⟨simplexMap f w, hspan_eq ▸ simplexMap_mem_faceSpan f hw⟩, ?_, rfl⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h_tot, Homeomorph.trans_apply, e_span]
    intro k
    change 0 < (faceBasis f).coord k (faceShift f ⟨simplexMap f w, simplexMap_mem_faceSpan f hw⟩)
    rw [faceBasis_coord_simplexMap f hw k]
    exact hk k

private lemma exists_pos_weights_of_mem_intrinsicInterior {D n : ℕ}
    {K : SimplicialComplex ℝ (Fin D → ℝ)} {f : Face K n} {x : Fin D → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ)))) :
    ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ simplexMap f w = x := by
  have hx' : x ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ)) := intrinsicInterior_subset hx
  obtain ⟨w, _, hw1, rfl⟩ := exists_weights_of_mem_convexHull f hx'
  refine ⟨w, (simplexMap_mem_intrinsicInterior_iff f hw1).mp hx, hw1, rfl⟩

end SimplexGeom

section CWBuilder

open scoped Classical in
private noncomputable def faceMapK {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : PartialEquiv (Fin n → ℝ) K.space where
  toFun x :=
    ⟨simplexMap f (cubeToSimplex n (clampBall n x)),
      K.convexHull_subset_space f.2.1 <|
        (simplexMap_mem_convexHull_iff f (sum_cubeToSimplex n (clampBall n x))).mpr fun k =>
          (cubeToSimplex_nonneg_iff n (clampBall n x)).mpr (clampBall_mem_closedBall n x) k⟩
  invFun y :=
    if hy : y.1 ∈ faceSpan f then
      simplexToCube n (fun k => (faceBasis f).coord k (faceShift f ⟨y.1, hy⟩))
    else 0
  source := ball 0 1
  target := Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ)))
  map_source' x hx := by
    simp only [Set.mem_preimage]
    rw [clampBall_eq_self (ball_subset_closedBall hx)]
    rw [simplexMap_mem_intrinsicInterior_iff f (sum_cubeToSimplex n x)]
    exact (cubeToSimplex_pos_iff n x).mpr hx
  map_target' y hy := by
    simp only [Set.mem_preimage] at hy
    have hyc : y.1 ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ)) := intrinsicInterior_subset hy
    have hyS : y.1 ∈ faceSpan f := convexHull_subset_affineSpan (f.1 : Set (Fin D → ℝ)) hyc
    rw [dif_pos hyS]
    set w : Fin (n + 1) → ℝ := fun k => (faceBasis f).coord k (faceShift f ⟨y.1, hyS⟩)
    have hw1 : ∑ k, w k = 1 := (faceBasis f).sum_coord_apply_eq_one _
    have hwpos : ∀ k, 0 < w k := by
      rw [← simplexMap_mem_intrinsicInterior_iff f hw1, simplexMap_faceBasis_coord f ⟨y.1, hyS⟩]
      exact hy
    rw [← cubeToSimplex_pos_iff n (simplexToCube n w), cubeToSimplex_simplexToCube hw1]
    exact hwpos
  left_inv' x hx := by
    have hxcl : x ∈ closedBall (0 : Fin n → ℝ) 1 := ball_subset_closedBall hx
    have hval : (⟨simplexMap f (cubeToSimplex n (clampBall n x)),
        K.convexHull_subset_space f.2.1 <|
          (simplexMap_mem_convexHull_iff f (sum_cubeToSimplex n (clampBall n x))).mpr fun k =>
            (cubeToSimplex_nonneg_iff n (clampBall n x)).mpr
              (clampBall_mem_closedBall n x) k⟩ : K.space).1 =
        simplexMap f (cubeToSimplex n x) := by
      simp [clampBall_eq_self hxcl]
    have hxS : simplexMap f (cubeToSimplex n x) ∈ faceSpan f :=
      simplexMap_mem_faceSpan f (sum_cubeToSimplex n x)
    have hxS' : (⟨simplexMap f (cubeToSimplex n (clampBall n x)),
        K.convexHull_subset_space f.2.1 <|
          (simplexMap_mem_convexHull_iff f (sum_cubeToSimplex n (clampBall n x))).mpr fun k =>
            (cubeToSimplex_nonneg_iff n (clampBall n x)).mpr
              (clampBall_mem_closedBall n x) k⟩ : K.space).1 ∈ faceSpan f := by
      rw [hval]; exact hxS
    change (if hy : _ then simplexToCube n (fun k => (faceBasis f).coord k (faceShift f ⟨_, hy⟩))
      else 0) = x
    rw [dif_pos hxS']
    have hcoord : (fun k => (faceBasis f).coord k (faceShift f ⟨_, hxS'⟩)) = cubeToSimplex n x := by
      ext k
      have hsub : (⟨_, hxS'⟩ : faceSpan f) = ⟨simplexMap f (cubeToSimplex n x), hxS⟩ :=
        Subtype.ext hval
      rw [hsub]
      exact faceBasis_coord_simplexMap f (sum_cubeToSimplex n x) k
    rw [hcoord, simplexToCube_cubeToSimplex]
  right_inv' y hy := by
    simp only [Set.mem_preimage] at hy
    have hyc : y.1 ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ)) := intrinsicInterior_subset hy
    have hyS : y.1 ∈ faceSpan f := convexHull_subset_affineSpan (f.1 : Set (Fin D → ℝ)) hyc
    rw [dif_pos hyS]
    set w : Fin (n + 1) → ℝ := fun k => (faceBasis f).coord k (faceShift f ⟨y.1, hyS⟩)
    have hw1 : ∑ k, w k = 1 := (faceBasis f).sum_coord_apply_eq_one _
    have hwnn : ∀ k, 0 ≤ w k := by
      rw [← simplexMap_mem_convexHull_iff f hw1, simplexMap_faceBasis_coord f ⟨y.1, hyS⟩]
      exact hyc
    have hcl : simplexToCube n w ∈ closedBall (0 : Fin n → ℝ) 1 := by
      rw [← cubeToSimplex_nonneg_iff n, cubeToSimplex_simplexToCube hw1]
      exact hwnn
    apply Subtype.ext
    change simplexMap f (cubeToSimplex n (clampBall n (simplexToCube n w))) = y.1
    rw [clampBall_eq_self hcl, cubeToSimplex_simplexToCube hw1]
    exact simplexMap_faceBasis_coord f ⟨y.1, hyS⟩

private lemma faceMapK_continuous {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Continuous (faceMapK f) :=
  ((continuous_simplexMap f).comp ((continuous_cubeToSimplex n).comp (continuous_clampBall n))).subtype_mk _

open scoped Classical in
private lemma faceMapK_continuousOn_symm {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : ContinuousOn (faceMapK f).symm (faceMapK f).target := by
  have htarget_sub : (faceMapK f).target ⊆ Subtype.val ⁻¹' (faceSpan f : Set (Fin D → ℝ)) := by
    intro y hy
    exact convexHull_subset_affineSpan (f.1 : Set (Fin D → ℝ)) (intrinsicInterior_subset hy)
  let coordMap : (faceMapK f).target → Fin (n + 1) → ℝ := fun y k =>
    (faceBasis f).coord k (faceShift f ⟨y.1.1, htarget_sub y.2⟩)
  have hcoord_cont : Continuous coordMap := by
    rw [continuous_pi_iff]
    intro k
    have hshift_cont : Continuous (fun y : (faceMapK f).target =>
        faceShift f ⟨y.1.1, htarget_sub y.2⟩) :=
      (faceShift f).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact (continuous_barycentric_coord (faceBasis f) k).comp hshift_cont
  have hmaps : Set.MapsTo coordMap Set.univ {w : Fin (n + 1) → ℝ | ∑ k, w k = 1} := by
    intro y _
    exact (faceBasis f).sum_coord_apply_eq_one _
  have hcomp : Continuous (fun y : (faceMapK f).target => simplexToCube n (coordMap y)) :=
    (continuousOn_simplexToCube n).comp_continuous hcoord_cont fun y => hmaps (Set.mem_univ y)
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcomp.congr fun y => ?_
  have hy' : y.1.1 ∈ faceSpan f := htarget_sub y.2
  change simplexToCube n (coordMap y) =
    if hy : y.1.1 ∈ faceSpan f then
      simplexToCube n (fun k => (faceBasis f).coord k (faceShift f ⟨y.1.1, hy⟩))
    else 0
  rw [dif_pos hy']

private lemma faceMapK_injOn_closedBall {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) : Set.InjOn (faceMapK f) (closedBall 0 1) := by
  intro x₁ hx₁ x₂ hx₂ he
  have hval : simplexMap f (cubeToSimplex n x₁) = simplexMap f (cubeToSimplex n x₂) := by
    have h1 := congrArg Subtype.val he
    change simplexMap f (cubeToSimplex n (clampBall n x₁)) =
      simplexMap f (cubeToSimplex n (clampBall n x₂)) at h1
    rwa [clampBall_eq_self hx₁, clampBall_eq_self hx₂] at h1
  have hw := simplexMap_injOn f (sum_cubeToSimplex n x₁) (sum_cubeToSimplex n x₂) hval
  have hleft := congrArg (simplexToCube n) hw
  simpa only [simplexToCube_cubeToSimplex] using hleft

private lemma faceMapK_image_closedBall {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) :
    faceMapK f '' closedBall 0 1 =
      Subtype.val ⁻¹' convexHull ℝ (f.1 : Set (Fin D → ℝ)) := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change simplexMap f (cubeToSimplex n (clampBall n x)) ∈ convexHull ℝ (f.1 : Set (Fin D → ℝ))
    rw [clampBall_eq_self hx, simplexMap_mem_convexHull_iff f (sum_cubeToSimplex n x)]
    exact (cubeToSimplex_nonneg_iff n x).mpr hx
  · intro hy
    obtain ⟨w, hw0, hw1, hwy⟩ := exists_weights_of_mem_convexHull f hy
    refine ⟨simplexToCube n w, ?_, ?_⟩
    · rw [← cubeToSimplex_nonneg_iff n, cubeToSimplex_simplexToCube hw1]
      exact hw0
    · apply Subtype.ext
      change simplexMap f (cubeToSimplex n (clampBall n (simplexToCube n w))) = y.1
      have hcl : simplexToCube n w ∈ closedBall (0 : Fin n → ℝ) 1 := by
        rw [← cubeToSimplex_nonneg_iff n, cubeToSimplex_simplexToCube hw1]
        exact hw0
      rw [clampBall_eq_self hcl, cubeToSimplex_simplexToCube hw1, hwy]

private lemma faceMapK_image_ball {D n : ℕ} {K : SimplicialComplex ℝ (Fin D → ℝ)}
    (f : Face K n) :
    faceMapK f '' ball 0 1 =
      Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))) := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change simplexMap f (cubeToSimplex n (clampBall n x)) ∈
      intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ)))
    rw [clampBall_eq_self (ball_subset_closedBall hx),
      simplexMap_mem_intrinsicInterior_iff f (sum_cubeToSimplex n x)]
    exact (cubeToSimplex_pos_iff n x).mpr hx
  · intro hy
    obtain ⟨w, hw0, hw1, hwy⟩ := exists_pos_weights_of_mem_intrinsicInterior hy
    refine ⟨simplexToCube n w, ?_, ?_⟩
    · rw [← cubeToSimplex_pos_iff n, cubeToSimplex_simplexToCube hw1]
      exact hw0
    · apply Subtype.ext
      change simplexMap f (cubeToSimplex n (clampBall n (simplexToCube n w))) = y.1
      have hcl : simplexToCube n w ∈ closedBall (0 : Fin n → ℝ) 1 := by
        rw [← cubeToSimplex_nonneg_iff n, cubeToSimplex_simplexToCube hw1]
        exact fun k => (hw0 k).le
      rw [clampBall_eq_self hcl, cubeToSimplex_simplexToCube hw1, hwy]

private lemma face_eq_of_not_disjoint_intrinsicInterior {D n m : ℕ}
    {K : SimplicialComplex ℝ (Fin D → ℝ)} {f : Face K n} {g : Face K m}
    {x : Fin D → ℝ}
    (hf : x ∈ intrinsicInterior ℝ (convexHull ℝ (f.1 : Set (Fin D → ℝ))))
    (hg : x ∈ intrinsicInterior ℝ (convexHull ℝ (g.1 : Set (Fin D → ℝ)))) :
    f.1 = g.1 := by
  have hsub : ∀ {a b : ℕ} {fa : Face K a} {fb : Face K b},
      x ∈ intrinsicInterior ℝ (convexHull ℝ (fa.1 : Set (Fin D → ℝ))) →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (fb.1 : Set (Fin D → ℝ))) →
      fa.1 ⊆ fb.1 := by
    intro a b fa fb hfa hfb v hv
    have hinter : x ∈ convexHull ℝ ((fa.1 ∩ fb.1 : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
      rw [Finset.coe_inter, ← K.convexHull_inter_convexHull fa.2.1 fb.2.1]
      exact ⟨intrinsicInterior_subset hfa, intrinsicInterior_subset hfb⟩
    rw [Finset.convexHull_eq] at hinter
    obtain ⟨w', hw'0, hw'1, hw'eq⟩ := hinter
    obtain ⟨w, hw0, hw1, hweq⟩ := exists_pos_weights_of_mem_intrinsicInterior hfa
    let w'' : Fin (a + 1) → ℝ := fun k =>
      if faceVerts fa k ∈ fa.1 ∩ fb.1 then w' (faceVerts fa k) else 0
    have hbij : ∀ u ∈ fa.1 ∩ fb.1, ∃! k : Fin (a + 1), faceVerts fa k = u := by
      intro u hu
      have hu' : u ∈ fa.1 := (Finset.mem_inter.mp hu).1
      obtain ⟨k, hk⟩ := (range_faceVerts fa).superset hu'
      refine ⟨k, hk, fun k' hk' => ?_⟩
      have hinj : Function.Injective (faceVerts fa) := (affineIndependent_faceVerts fa).injective
      exact hinj (hk'.trans hk.symm)
    have hw''1 : ∑ k, w'' k = 1 := by
      rw [← hw'1]
      have hsum_filter : ∑ k, w'' k =
          ∑ k ∈ Finset.univ.filter (fun k => faceVerts fa k ∈ fa.1 ∩ fb.1), w' (faceVerts fa k) := by
        simp [w'', Finset.sum_ite]
      rw [hsum_filter]
      refine Finset.sum_nbij (faceVerts fa) ?_ ?_ ?_ ?_
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ he
        exact (affineIndependent_faceVerts fa).injective he
      · intro u hu
        obtain ⟨k, hk, _⟩ := hbij u hu
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm ▸ hu⟩), hk⟩
      · intro k _
        rfl
    have hw''eq : simplexMap fa w'' = x := by
      rw [← hw'eq]
      change ∑ k, w'' k • faceVerts fa k = (fa.1 ∩ fb.1).centerMass w' id
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw'1]
      have hsum_filter : ∑ k, w'' k • faceVerts fa k =
          ∑ k ∈ Finset.univ.filter (fun k => faceVerts fa k ∈ fa.1 ∩ fb.1),
            w' (faceVerts fa k) • faceVerts fa k := by
        simp [w'', Finset.sum_ite]
      rw [hsum_filter]
      refine Finset.sum_nbij (faceVerts fa) ?_ ?_ ?_ ?_
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ he
        exact (affineIndependent_faceVerts fa).injective he
      · intro u hu
        obtain ⟨k, hk, _⟩ := hbij u hu
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm ▸ hu⟩), hk⟩
      · intro k _
        rfl
    have hweq' : w'' = w := simplexMap_injOn fa hw''1 hw1 (hw''eq.trans hweq.symm)
    obtain ⟨k, hk⟩ := (range_faceVerts fa).superset hv
    by_contra hnv
    have hwk0 : w k = 0 := by
      rw [← hweq']
      simp [w'', hk, hnv]
    exact (hw0 k).ne' hwk0
  exact Finset.Subset.antisymm (hsub hf hg) (hsub hg hf)

end CWBuilder

theorem OMA.solution : type_of% @OMA.S_mo_251600.main := by
  intro D K hLF X _ e
  let C : CWComplex (Set.univ : Set X) :=
    { cell := fun n => ULift (Face K n)
      map := fun n i => (faceMapK i.down).transEquiv e.toEquiv
      source_eq := fun n i => rfl
      continuousOn := fun n i =>
        e.continuous.comp_continuousOn (faceMapK_continuous i.down).continuousOn
      continuousOn_symm := fun n i =>
        (faceMapK_continuousOn_symm i.down).comp e.symm.continuous.continuousOn
          fun y hy => by
            simp only [PartialEquiv.transEquiv] at hy
            exact hy
      pairwiseDisjoint' := by
        rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
        change Disjoint _ _
        rw [Set.disjoint_iff]
        rintro z ⟨hz1, hz2⟩
        simp only [Set.mem_image, PartialEquiv.transEquiv_apply, Homeomorph.coe_toEquiv] at hz1 hz2
        obtain ⟨x₁, hx₁, rfl⟩ := hz1
        obtain ⟨x₂, hx₂, hx2eq⟩ := hz2
        have hKeq : faceMapK i.down x₁ = faceMapK j.down x₂ := e.injective hx2eq.symm
        have h1 : (faceMapK i.down x₁).1 ∈
            intrinsicInterior ℝ (convexHull ℝ (i.down.1 : Set (Fin D → ℝ))) := by
          have := Set.mem_image_of_mem (faceMapK i.down) hx₁
          rw [faceMapK_image_ball] at this
          exact this
        have h2 : (faceMapK i.down x₁).1 ∈
            intrinsicInterior ℝ (convexHull ℝ (j.down.1 : Set (Fin D → ℝ))) := by
          rw [hKeq]
          have := Set.mem_image_of_mem (faceMapK j.down) hx₂
          rw [faceMapK_image_ball] at this
          exact this
        have hfeq : i.down.1 = j.down.1 := face_eq_of_not_disjoint_intrinsicInterior h1 h2
        have hnm : n = m := by
          have hi := i.down.2.2
          have hj := j.down.2.2
          rw [hfeq] at hi
          omega
        subst hnm
        apply hne
        congr 1
        exact ULift.ext _ _ (Subtype.ext hfeq)
      mapsTo' := fun n i => by
        classical
        cases n with
        | zero =>
          refine ⟨fun _ => ∅, fun x hx => ?_⟩
          exfalso
          have hsub : Subsingleton (Fin 0 → ℝ) := inferInstance
          simp [Metric.sphere_eq_empty_of_subsingleton] at hx
        | succ m =>
          let I : ∀ l, Finset (ULift (Face K l)) := fun l =>
            (i.down.1.powersetCard (l + 1)).attach.image fun t =>
              ULift.up ⟨t.1, K.down_closed i.down.2.1 (Finset.mem_powersetCard.mp t.2).1
                (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp t.2).2]; positivity)),
                (Finset.mem_powersetCard.mp t.2).2⟩
          refine ⟨I, fun x hx => ?_⟩
          rw [mem_sphere_iff_norm, sub_zero] at hx
          have hxcl : x ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 := by
            rw [mem_closedBall, dist_zero_right]; exact hx.le
          have hxnb : x ∉ ball (0 : Fin (m + 1) → ℝ) 1 := by
            rw [mem_ball, dist_zero_right]; exact hx.not_lt
          have hwnn := (cubeToSimplex_nonneg_iff (m + 1) x).mpr hxcl
          have hwnpos : ¬ ∀ k, 0 < cubeToSimplex (m + 1) x k := by
            rwa [cubeToSimplex_pos_iff (m + 1) x]
          push Not at hwnpos
          obtain ⟨k, hk⟩ := hwnpos
          have hwk0 : cubeToSimplex (m + 1) x k = 0 := le_antisymm hk (hwnn k)
          let t : Finset (Fin D → ℝ) := i.down.1.erase (faceVerts i.down k)
          have htsub : t ⊆ i.down.1 := Finset.erase_subset _ _
          have htcard : t.card = m + 1 := by
            rw [Finset.card_erase_of_mem (faceVerts_mem i.down k), i.down.2.2]
            omega
          have htmem : t ∈ K.faces := K.down_closed i.down.2.1 htsub
            (Finset.card_pos.mp (by rw [htcard]; positivity))
          let ft : Face K m := ⟨t, htmem, htcard⟩
          have hmemI : ULift.up ft ∈ I m := by
            simp only [I, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨t, Finset.mem_powersetCard.mpr ⟨htsub, htcard⟩, ?_⟩
            rfl
          have hmem_conv : (faceMapK i.down x).1 ∈ convexHull ℝ (t : Set (Fin D → ℝ)) := by
            change simplexMap i.down (cubeToSimplex (m + 1) (clampBall (m + 1) x)) ∈
              convexHull ℝ (t : Set (Fin D → ℝ))
            rw [clampBall_eq_self hxcl]
            set w := cubeToSimplex (m + 1) x
            have hw1 : ∑ j, w j = 1 := sum_cubeToSimplex (m + 1) x
            have hsum_erase : (Finset.univ.erase k).sum w = 1 := by
              have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
              linarith
            have hsm : simplexMap i.down w =
                (Finset.univ.erase k).centerMass w (faceVerts i.down) := by
              rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_erase]
              simp only [simplexMap]
              rw [← Finset.add_sum_erase Finset.univ (fun j => w j • faceVerts i.down j)
                (Finset.mem_univ k), hwk0, zero_smul, zero_add]
            rw [hsm]
            refine (Finset.univ.erase k).centerMass_mem_convexHull (fun j _ => hwnn j)
              (by simp [hsum_erase]) fun j hj => ?_
            simp only [Finset.mem_coe]
            exact Finset.mem_erase.mpr
              ⟨fun he => (Finset.mem_erase.mp hj).1 ((affineIndependent_faceVerts i.down).injective he),
                faceVerts_mem i.down j⟩
          have hmem_img : faceMapK i.down x ∈ faceMapK ft '' closedBall 0 1 := by
            rw [faceMapK_image_closedBall]
            exact hmem_conv
          obtain ⟨y, hycl, hyeq⟩ := hmem_img
          simp only [Set.mem_iUnion, exists_prop]
          refine ⟨m, Nat.lt_succ_self m, ULift.up ft, hmemI, y, hycl, ?_⟩
          simp only [PartialEquiv.transEquiv_apply, Homeomorph.coe_toEquiv]
          exact congrArg e hyeq
      closed' := fun A _ hA => by
        rw [← e.isClosed_preimage]
        rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨U, hUy, hUfin⟩ := hLF y.1
        let F : Set K.faces := {s : K.faces | (convexHull ℝ (s.1 : Set (Fin D → ℝ)) ∩ U).Nonempty}
        have hF : F.Finite := hUfin
        let B : Set K.space := ⋃ s ∈ F, (e ⁻¹' A) ∩ Subtype.val ⁻¹' convexHull ℝ (s.1 : Set (Fin D → ℝ))
        have hBclosed : IsClosed B := by
          refine hF.isClosed_biUnion fun s _ => ?_
          have hcard : ∃ n, s.1.card = n + 1 :=
            ⟨s.1.card - 1, (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces s.2))).symm⟩
          obtain ⟨n, hn⟩ := hcard
          let f : Face K n := ⟨s.1, s.2, hn⟩
          have heq : (e ⁻¹' A) ∩ Subtype.val ⁻¹' convexHull ℝ (s.1 : Set (Fin D → ℝ)) =
              e ⁻¹' (A ∩ ((faceMapK f).transEquiv e.toEquiv) '' closedBall 0 1) := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image,
              PartialEquiv.transEquiv_apply, Homeomorph.coe_toEquiv]
            constructor
            · rintro ⟨hzA, hzc⟩
              have hzc' : z ∈ faceMapK f '' closedBall 0 1 := by
                rw [faceMapK_image_closedBall]
                exact hzc
              obtain ⟨x, hxcl, hxz⟩ := hzc'
              exact ⟨hzA, x, hxcl, congrArg e hxz⟩
            · rintro ⟨hzA, x, hxcl, hxz⟩
              refine ⟨hzA, ?_⟩
              have hxz' : faceMapK f x = z := e.injective hxz
              have : z ∈ faceMapK f '' closedBall 0 1 := ⟨x, hxcl, hxz'⟩
              rw [faceMapK_image_closedBall] at this
              exact this
          rw [heq]
          exact (hA n (ULift.up f)).preimage e.continuous
        have hyB : y ∉ B := by
          intro hyB
          simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop] at hyB
          obtain ⟨_, _, hyA, _⟩ := hyB
          exact hy hyA
        have hVnhds : Subtype.val ⁻¹' U ∩ Bᶜ ∈ 𝓝 y :=
          Filter.inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hUy)
            (hBclosed.isOpen_compl.mem_nhds hyB)
        refine Filter.mem_of_superset hVnhds ?_
        intro z ⟨hzU, hzB⟩ hzA
        apply hzB
        obtain ⟨s, hs, hzs⟩ := K.mem_space_iff.mp z.2
        simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
        exact ⟨⟨s, hs⟩, ⟨z.1, hzs, hzU⟩, hzA, hzs⟩
      union' := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (e.symm x).2
        have hne : s.Nonempty := K.nonempty_of_mem_faces hs
        let n := s.card - 1
        have hn : s.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
        let f : Face K n := ⟨s, hs, hn⟩
        have hmem : e.symm x ∈ faceMapK f '' closedBall 0 1 := by
          rw [faceMapK_image_closedBall]
          exact hxs
        obtain ⟨u, hu, hue⟩ := hmem
        refine ⟨n, ULift.up f, u, hu, ?_⟩
        change e ((faceMapK f) u) = x
        rw [hue, e.apply_symm_apply] }
  refine ⟨C, fun _ => Equiv.ulift, fun n i => ⟨?_, ?_, ?_⟩⟩
  · intro x₁ hx₁ x₂ hx₂ he
    change e (faceMapK i.down x₁) = e (faceMapK i.down x₂) at he
    exact faceMapK_injOn_closedBall i.down hx₁ hx₂ (e.injective he)
  · ext y
    dsimp only [C]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨faceMapK i.down x, ?_, rfl⟩
      rw [← faceMapK_image_closedBall]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← faceMapK_image_closedBall] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, rfl⟩
  · ext y
    dsimp only [C]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨faceMapK i.down x, ?_, rfl⟩
      rw [← faceMapK_image_ball]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← faceMapK_image_ball] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, rfl⟩
