import OMAStatements.S_mo_511021

-- Problem: A limiting problem for constants arising from an iterated harmonic sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_511021.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Filter
open scoped Topology

namespace MO511021

open OMA.S_mo_511021

noncomputable def S (r n : ℕ) : ℝ := partialSum r (n+1)

theorem M_at_zero (r : ℕ) : M r 0 = 1 := by
  induction r with
  | zero => simp [M]
  | succ r ih => simp [M, ih]

theorem M_pos (r n : ℕ) : 0 < M r n := by
  induction r generalizing n with
  | zero => simp [M]; positivity
  | succ r ih =>
    rw [M]
    apply mul_pos (ih n)
    exact Finset.sum_pos (fun p _ => inv_pos.mpr (ih p)) ⟨0, Finset.mem_range.mpr (by omega)⟩

theorem S_zero (r : ℕ) : S r 0 = 1 := by simp [S, partialSum, M_at_zero]

theorem S_succ (r n : ℕ) : S r (n+1) = S r n + (M r (n+1))⁻¹ := by
  simp only [S, partialSum, Finset.sum_range_succ]

theorem S_ge_one (r n : ℕ) : 1 ≤ S r n := by
  induction n with
  | zero => rw [S_zero]
  | succ n ih =>
    rw [S_succ]
    linarith [inv_pos.mpr (M_pos r (n+1))]

theorem S_pos (r n : ℕ) : 0 < S r n := lt_of_lt_of_le zero_lt_one (S_ge_one r n)

theorem M_step (r n : ℕ) : M (r+1) n = M r n * S r n := by rfl

theorem M_lower (r n : ℕ) : (r : ℝ) + n + 2 ≤ M r (n+1) := by
  induction r with
  | zero => simp [M]; linarith
  | succ r ih =>
    rw [M_step, S_succ, mul_add, mul_inv_cancel₀ (M_pos r (n+1)).ne']
    have h := mul_le_mul_of_nonneg_left (S_ge_one r n) (M_pos r (n+1)).le
    push_cast
    linarith

noncomputable def err (r n : ℕ) : ℝ := 1 + Real.log (S r n) - S (r+1) n

theorem err_zero (r : ℕ) : err r 0 = 0 := by simp [err, S_zero]

theorem err_step (r n : ℕ) :
    0 ≤ err r (n+1) - err r n ∧
    err r (n+1) - err r n ≤ 1 / ((r : ℝ)+n+2) - 1 / ((r : ℝ)+n+3) := by
  let a := M (r+1) (n+1)
  let t : ℝ := (r : ℝ) + n + 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hta : t+1 ≤ a := by
    have h := M_lower (r+1) n
    push_cast at h
    dsimp [a, t]
    linarith
  have ha : 0 < a := by linarith
  have ham : 0 < a-1 := by linarith
  have hm := M_pos r (n+1)
  have hs := S_pos r (n+1)
  have hs0 := S_pos r n
  have hsplit : S r (n+1) = S r n + (M r (n+1))⁻¹ := S_succ r n
  have haeq : a = M r (n+1) * S r (n+1) := M_step r (n+1)
  have hratio : S r n / S r (n+1) = (a-1)/a := by
    apply (div_eq_div_iff hs.ne' ha.ne').mpr
    have hmul : S r n * M r (n+1) = a-1 := by
      rw [haeq, hsplit, mul_add, mul_inv_cancel₀ hm.ne']
      ring
    calc
      S r n * a = (S r n * M r (n+1)) * S r (n+1) := by rw [haeq]; ring
      _ = (a-1) * S r (n+1) := by rw [hmul]
  have hid : err r (n+1) - err r n = -Real.log ((a-1)/a) - a⁻¹ := by
    rw [← hratio, Real.log_div hs0.ne' hs.ne']
    unfold err
    rw [S_succ (r+1) n]
    dsimp only [a]
    ring
  have hpos : 0 < (a-1)/a := div_pos ham ha
  have hl := Real.log_le_sub_one_of_pos hpos
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hu
  rw [hid]
  constructor
  · have hh : (a-1)/a - 1 = -a⁻¹ := by field_simp [ha.ne']; ring
    linarith
  · have hh : ((a-1)/a)⁻¹ - 1 - a⁻¹ = 1/(a*(a-1)) := by
      field_simp [ha.ne', ham.ne']
      ring
    have hc : t*(t+1) ≤ a*(a-1) := by
      calc
        t*(t+1) ≤ (a-1)*a := mul_le_mul (by linarith) hta (by linarith) ham.le
        _ = a*(a-1) := mul_comm _ _
    have hi := one_div_le_one_div_of_le (mul_pos ht (by linarith : 0 < t+1)) hc
    have htel : 1/(t*(t+1)) = 1/t - 1/(t+1) := by
      field_simp [ht.ne', (by linarith : t+1 ≠ 0)]
      ring
    have ht3 : (r : ℝ)+n+3 = t+1 := by dsimp [t]; ring
    rw [ht3]
    change -Real.log ((a-1)/a) - a⁻¹ ≤ 1/t - 1/(t+1)
    linarith

theorem err_mono (r : ℕ) : Monotone (err r) :=
  monotone_nat_of_le_succ (fun n => by linarith [(err_step r n).1])

theorem err_bound (r n : ℕ) :
    err r n ≤ 1/((r : ℝ)+2) - 1/((r : ℝ)+n+2) := by
  induction n with
  | zero => simp [err_zero]
  | succ n ih =>
    have h := (err_step r n).2
    have heq : (r : ℝ)+(↑(n+1) : ℝ)+2 = (r : ℝ)+n+3 := by push_cast; ring
    rw [heq]
    linarith

theorem err_le (r n : ℕ) : err r n ≤ 1/((r : ℝ)+2) := by
  have hp : 0 ≤ 1/((r : ℝ)+n+2) := by positivity
  linarith [err_bound r n]

theorem err_bdd (r : ℕ) : BddAbove (Set.range (err r)) :=
  ⟨_, fun _ ⟨n, hn⟩ => hn ▸ err_le r n⟩

noncomputable def e (r : ℕ) : ℝ := ⨆ n, err r n

theorem err_lim (r : ℕ) : Tendsto (err r) atTop (𝓝 (e r)) :=
  tendsto_atTop_ciSup (err_mono r) (err_bdd r)

theorem e_nonneg (r : ℕ) : 0 ≤ e r := by
  rw [← err_zero r]
  exact le_ciSup (err_bdd r) 0

theorem e_le (r : ℕ) : e r ≤ 1/((r : ℝ)+2) :=
  ciSup_le (err_le r)

private lemma forward_index :
    Tendsto (fun n : ℕ => n + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

private lemma of_shift {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => f (n + 1)) atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  have hp : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + 1)] with n hn
    omega
  apply (h.comp hp).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change f (n - 1 + 1) = f n
  rw [Nat.sub_add_cancel hn]

private noncomputable def refArg (j n : ℕ) : ℝ :=
  iterLog j ((n + 1 : ℕ) : ℝ)

private lemma refArg_top (j : ℕ) : Tendsto (refArg j) atTop atTop := by
  induction j with
  | zero =>
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp forward_index
  | succ j ih =>
    exact Real.tendsto_log_atTop.comp ih

private lemma log_gap {A B : ℕ → ℝ} {c : ℝ} (hA : ∀ n, 0 < A n)
    (hB : Tendsto B atTop atTop)
    (hd : Tendsto (fun n => A n - B n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (A n) - Real.log (B n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hB
  have hpos : ∀ᶠ n in atTop, 1 ≤ B n := hB.eventually (eventually_ge_atTop 1)
  have ht : Tendsto (fun n => (A n - B n) * (B n)⁻¹ + 1) atTop (𝓝 (c * 0 + 1)) :=
    (hd.mul hi).add tendsto_const_nhds
  have hr : Tendsto (fun n => A n / B n) atTop (𝓝 1) := by
    simp only [mul_zero, zero_add] at ht
    apply ht.congr'
    filter_upwards [hpos] with n hn
    have hb : B n ≠ 0 := by linarith
    field_simp [hb]; ring
  have hl : Tendsto (fun n => Real.log (A n / B n)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [hpos] with n hn
  exact Real.log_div (ne_of_gt (hA n)) (by linarith)

private noncomputable def depthConstant : ℕ → ℝ
  | 0 => Real.eulerMascheroniConstant
  | r + 1 => 1 - e r

private lemma depth_limit (r : ℕ) :
    Tendsto (fun n => S r n - refArg (r + 1) n) atTop (𝓝 (depthConstant r)) := by
  induction r with
  | zero =>
    have hh (n : ℕ) : S 0 n = (harmonic (n + 1) : ℝ) := by
      simp [S, partialSum, M, harmonic]
    simpa only [hh, refArg, iterLog, depthConstant, Function.comp_def] using
      (Real.tendsto_harmonic_sub_log.comp forward_index)
  | succ r ih =>
    have hl := log_gap (S_pos r) (refArg_top (r + 1)) ih
    have hn : Tendsto (fun n => 1 + (Real.log (S r n) - Real.log (refArg (r + 1) n))
          - err r n) atTop (𝓝 (1 + 0 - e r)) :=
      (tendsto_const_nhds.add hl).sub (err_lim r)
    have hid (n : ℕ) : S (r + 1) n - refArg (r + 1 + 1) n =
        1 + (Real.log (S r n) - Real.log (refArg (r + 1) n)) - err r n := by
      change S (r + 1) n - Real.log (refArg (r + 1) n) = _
      rw [err]
      ring
    simpa only [hid, depthConstant, add_zero] using hn

private lemma e_limit_zero : Tendsto e atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hc.eventually (eventually_ge_atTop b)] with n hn
    change b ≤ (n : ℝ) + 2
    change b ≤ (n : ℝ) at hn
    linarith
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp ht)
  exact squeeze_zero e_nonneg e_le hu

noncomputable def constants : ℕ → ℝ
  | 0 => 0
  | r + 1 => 1 - e r

theorem positive_depth (r : ℕ) (hr : 0 < r) :
    Tendsto (fun N : ℕ => partialSum r N - iterLog (r + 1) N) atTop (𝓝 (constants r)) := by
  cases r with
  | zero => omega
  | succ r =>
    apply of_shift
    exact depth_limit (r + 1)

theorem constants_lim : Tendsto constants atTop (𝓝 1) := by
  apply of_shift
  have h : Tendsto (fun r => 1 - e r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub e_limit_zero
  simpa only [constants, sub_zero] using h

end MO511021

theorem OMA.solution : type_of% @OMA.S_mo_511021.main :=
  ⟨MO511021.constants, MO511021.positive_depth, MO511021.constants_lim⟩

