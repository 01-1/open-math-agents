import OMAStatements.S_mo_57962
import Mathlib
open Finset Filter Topology
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro m n _ _ A hA
  classical
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let D (x : Fin n → ℝ) (i : Fin m) := ∑ j, A i j * x j
  let P (x : Fin n → ℝ) := (∏ j, x j)^m
  let Q (x : Fin n → ℝ) := (∏ i, D x i)^n
  let F (x : Fin n → ℝ) := P x / Q x
  have dpos {x} (hx : x ∈ stdSimplex ℝ (Fin n)) (i) : 0 < D x i := by
    have hp : ∃ j, 0 < x j := by
      by_contra! h
      have := sum_nonpos (s := univ) (fun j _ => h j)
      linarith [hx.2]
    obtain ⟨j,hj⟩ := hp
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hx.1 k)) ⟨j, mem_univ _, mul_pos (hA i j) hj⟩
  have qpos {x} (hx : x ∈ stdSimplex ℝ (Fin n)) : 0 < Q x := pow_pos (prod_pos fun i _ => dpos hx i) _
  let u : Fin n → ℝ := fun _ => 1 / n
  have hu : u ∈ stdSimplex ℝ (Fin n) := ⟨fun _ => by dsimp [u]; positivity, by simp [u, hn.ne']⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn ⟨u,hu⟩ (f := F) (by
    apply ContinuousOn.div _ _ (fun y hy => (qpos hy).ne') <;> dsimp [P,Q,D] <;> fun_prop)
  have hfu : 0 < F u := div_pos (pow_pos (prod_pos fun j _ => (one_div_pos.mpr hn : 0 < u j)) _) (qpos hu)
  have hfx : 0 < F x := hfu.trans_le (hmax hu)
  have xpos (j) : 0 < x j := by
    refine (hx.1 j).lt_of_ne (fun he => ?_)
    have hz := Finset.prod_eq_zero (mem_univ j) he.symm
    simp [F,P,hz,NeZero.ne m] at hfx
  have global {y : Fin n → ℝ} (hy : ∀ j, 0 < y j) : F y ≤ F x := by
    let s := ∑ j, y j
    have hs : 0 < s := sum_pos (fun j _ => hy j) univ_nonempty
    let z := fun j => s⁻¹ * y j
    have hz : z ∈ stdSimplex ℝ (Fin n) := ⟨fun j => mul_nonneg (inv_pos.mpr hs).le (hy j).le, by simp only [z,← mul_sum]; change s⁻¹ * s = 1; simp [hs.ne']⟩
    have hd (i) : D z i = s⁻¹ * D y i := by simp [D,z, mul_left_comm (A i _), mul_sum]
    have he : F z = F y := by
      simp only [F,P,Q,hd,z,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul,Nat.mul_comm n m]
      field_simp [hs.ne']
    exact he ▸ hmax hz
  refine ⟨fun i => 1 / (m * D x i), x, fun i => one_div_pos.mpr (mul_pos hm (dpos hx i)), xpos, ?_, ?_⟩
  · intro i
    simp only [mul_assoc,← mul_sum]
    change 1 / (m * D x i) * D x i = _
    field_simp [(dpos hx i).ne',hm.ne']
  · intro j
    let y (t : ℝ) (k : Fin n) := x k + if k = j then t else 0
    have dy (t i) : D (y t) i = D x i + A i j * t := by simp [D,y,mul_add,sum_add_distrib,mul_ite]
    let L (t : ℝ) := (m : ℝ) * ∑ k, Real.log (y t k) - (n : ℝ) * ∑ i, Real.log (D x i + A i j * t)
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, 0 < y t k := by
      filter_upwards [lt_mem_nhds (show -x j < 0 by linarith [xpos j])] with t ht k
      by_cases h : k = j
      · subst k; simp [y]; linarith
      · simpa [y,h] using xpos k
    have eqlog (t) (h : ∀ k, 0 < y t k) : L t = Real.log (F (y t)) := by
      have hD (i) : 0 < D (y t) i := sum_pos (fun k _ => mul_pos (hA i k) (h k)) univ_nonempty
      change L t = Real.log (P (y t) / Q (y t))
      rw [Real.log_div (show P (y t) ≠ 0 from (pow_pos (prod_pos fun k _ => h k) m).ne') (show Q (y t) ≠ 0 from (pow_pos (prod_pos fun i _ => hD i) n).ne')]
      simp only [P,Q,Real.log_pow,Real.log_prod (s := univ) (fun k _ => (h k).ne'),Real.log_prod (s := univ) (fun i _ => (hD i).ne')]; simp only [dy,L]
    have h0 : y 0 = x := by funext k; simp [y]
    have hloc : IsLocalMax L 0 := by
      filter_upwards [ev] with t ht
      rw [eqlog t ht,eqlog 0 (by simpa [h0] using xpos),h0]
      exact Real.log_le_log (div_pos (pow_pos (prod_pos fun k _ => ht k) _) (pow_pos (prod_pos fun i _ => sum_pos (fun k _ => mul_pos (hA i k) (ht k)) univ_nonempty) _)) (global ht)
    have derY (k) : HasDerivAt (fun t => Real.log (y t k)) (if k = j then 1 / x j else 0) 0 := by
      by_cases hk : k = j
      · subst k; simpa [y] using (((hasDerivAt_id (0:ℝ)).const_add (x j)).log (by simpa using (xpos j).ne'))
      · simp [y,hk,hasDerivAt_const]
    have derD (i) : HasDerivAt (fun t => Real.log (D x i + A i j * t)) (A i j / D x i) 0 := by
      simpa using ((((hasDerivAt_id (0:ℝ)).const_mul (A i j)).const_add (D x i)).log (by simpa using (dpos hx i).ne'))
    have he := (((HasDerivAt.fun_sum (u := univ) (fun k _ => derY k)).const_mul (m:ℝ)).sub ((HasDerivAt.fun_sum (u := univ) (fun i _ => derD i)).const_mul (n:ℝ))).deriv
    change deriv L 0 = _ at he
    rw [hloc.deriv_eq_zero] at he
    simp at he
    have he' : (∑ i, A i j / D x i) = m / (x j * n) := by
      apply (eq_div_iff (mul_pos (xpos j) hn).ne').2
      field_simp [(xpos j).ne'] at he
      nlinarith
    calc
      _ = (x j / m) * ∑ i, A i j / D x i := by rw [mul_sum]; apply sum_congr rfl; intro i _; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ = _ := by rw [he']; field_simp [hm.ne',(xpos j).ne',hn.ne']
