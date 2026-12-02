import OMAReductions.R_mo_437849_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_437849_R1.H2 := by
  intro K
  filter_upwards [Filter.eventually_ge_atTop (max ((K : ℝ)^3) (Real.exp 100))] with x hx
  have hK := (le_max_left ((K : ℝ)^3) (Real.exp 100)).trans hx
  have he := (le_max_right ((K : ℝ)^3) (Real.exp 100)).trans hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 100)) he
  have hx0 : 0 ≤ x := by linarith
  have hxlog : 100 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 100) he
  let y := x^((1 : ℝ)/3)
  have hy : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hc : y^3 = x := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  let k := ⌊y⌋₊
  let m := ⌈x⌉₊
  have hk0 : (k : ℝ) ≤ y := Nat.floor_le hy
  have hk1 : y < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hKk : K ≤ k := Nat.le_floor (by
    by_contra! h
    have hlt : y^3 < (K:ℝ)^3 := pow_lt_pow_left₀ h hy (by decide)
    linarith)
  have hmlo : x ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) < x+1 := Nat.ceil_lt_add_one hx0
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have logbound := Nat.pow_log_le_self 3 hm.ne'
  have hb : (3:ℝ)^(Nat.log 3 m) ≤ m := by exact_mod_cast logbound
  have h2x : (m:ℝ) ≤ 2*x := by linarith
  have hlog := Real.log_le_log (by positivity) (hb.trans h2x)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog
  have hb0 : (0:ℝ) ≤ Nat.log 3 m := by positivity
  have hmargin : (Nat.log 3 m:ℝ)+1 ≤ Real.log x := by
    nlinarith only [hlog,hb0,hxlog,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left (le_of_lt Real.log_three_gt_d9) hb0]
  refine ⟨k,m,hKk,?_,?_,hm,hmlo,?_,hk0,hk1.le⟩
  · exact_mod_cast ((pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)) hk0 3).trans (hc.symm ▸ hmlo))
  · apply Nat.ceil_le.mpr
    push_cast
    rw [← hc]
    exact pow_le_pow_left₀ hy hk1.le 3
  · nlinarith [sq_nonneg ((Nat.log 3 m:ℝ)+1), sq_le_sq' (by linarith : -Real.log x ≤ (Nat.log 3 m:ℝ)+1) hmargin]
