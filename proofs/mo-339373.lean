import OMAStatements.S_mo_339373
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.ProperSpace.Real

open scoped BigOperators
open OMA.S_mo_339373

private theorem connesSum_succ (n : ℕ) (x : ℝ) :
    connesSum (n + 1) x = connesSum n x + Real.sin (frequency n * x) ^ 2 := by
  exact Finset.sum_range_succ _ _

private theorem connesSum_nonneg (n : ℕ) (x : ℝ) : 0 ≤ connesSum n x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem first_two_bound (x : ℝ) : connesSum 2 x ≤ (2 : ℝ) - 7 / 16 := by
  have hfirst : connesSum 2 x = Real.sin x ^ 2 + Real.sin (x / 2) ^ 2 := by
    rw [connesSum_succ 1, connesSum_succ 0]
    norm_num [connesSum, frequency, div_eq_mul_inv, mul_comm]
  have hdouble : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    convert Real.sin_two_mul (x / 2) using 2
    ring
  have hcos : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hfirst, hdouble, mul_pow, mul_pow, hcos]
  nlinarith [sq_nonneg (Real.sin (x / 2) ^ 2 - 5 / 8)]

private theorem connesSum_upper (n : ℕ) (x : ℝ) :
    connesSum n x ≤ (n : ℝ) - (if 2 ≤ n then 7 / 16 else 0) := by
  have hlarge (m : ℕ) : connesSum (m + 2) x ≤ (m : ℝ) + 2 - 7 / 16 := by
    induction m with
    | zero => simpa using first_two_bound x
    | succ m ih =>
      rw [show m.succ + 2 = (m + 2) + 1 by omega, connesSum_succ]
      push_cast
      linarith [Real.sin_sq_le_one (frequency (m + 2) * x)]
  by_cases hn : 2 ≤ n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [if_pos hn, hm, Nat.add_comm 2 m, Nat.cast_add, Nat.cast_ofNat]
    exact hlarge m
  · rw [if_neg hn, sub_zero]
    interval_cases n
    · simp [connesSum]
    · simpa [connesSum, frequency] using Real.sin_sq_le_one x

private theorem frequency_pos (k : ℕ) : 0 < frequency k := by
  unfold frequency
  exact div_pos (by exact_mod_cast Nat.factorial_pos k) (by positivity)

-- Use the midpoint of the period containing the phase at the previous center.
private noncomputable def peakNear (a x : ℝ) : ℝ :=
  ((⌊a * x / Real.pi⌋ : ℝ) + 1 / 2) * Real.pi / a

private theorem peakNear_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.cos (a * peakNear a x) = 0 := by
  have hphase : a * peakNear a x = Real.pi / 2 + (⌊a * x / Real.pi⌋ : ℝ) * Real.pi := by
    unfold peakNear
    field_simp [ha.ne']
    ring
  rw [hphase, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

private theorem peakNear_dist {a : ℝ} (ha : 0 < a) (x : ℝ) :
    dist (peakNear a x) x ≤ Real.pi / (2 * a) := by
  let t := a * x / Real.pi
  let z : ℤ := ⌊t⌋
  have hl : (z : ℝ) ≤ t := Int.floor_le t
  have hu : t < (z : ℝ) + 1 := Int.lt_floor_add_one t
  have hrepr : peakNear a x - x = ((z : ℝ) + 1 / 2 - t) * (Real.pi / a) := by
    dsimp [peakNear, z, t]
    field_simp [ha.ne', Real.pi_pos.ne']
  have hpi : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [Real.dist_eq, hrepr, abs_mul, abs_of_pos hpi]
  have hb : |(z : ℝ) + 1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (1 / 2) * (Real.pi / a) := mul_le_mul_of_nonneg_right hb hpi.le
    _ = Real.pi / (2 * a) := by field_simp [ha.ne']

private noncomputable def center : ℕ → ℝ
  | 0 => peakNear (frequency 2) 0
  | n + 1 => peakNear (frequency (n + 1 + 2)) (center n)

private noncomputable def radius (n : ℕ) : ℝ :=
  Real.pi / ((n + 2).factorial : ℝ)

private theorem radius_pos (n : ℕ) : 0 < radius n :=
  div_pos Real.pi_pos (by exact_mod_cast Nat.factorial_pos (n + 2))

private theorem frequency_mul_radius (n : ℕ) :
    frequency (n + 2) * radius n = Real.pi / ((n : ℝ) + 3) := by
  have hf : ((n + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  unfold frequency radius
  push_cast
  field_simp [hf]
  ring

private theorem radius_succ (n : ℕ) : ((n : ℝ) + 3) * radius (n + 1) = radius n := by
  have hf : ((n + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  unfold radius
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hf]
  ring

private theorem center_cos (n : ℕ) : Real.cos (frequency (n + 2) * center n) = 0 := by
  cases n with
  | zero => exact peakNear_cos (frequency_pos 2) 0
  | succ n => exact peakNear_cos (frequency_pos (n + 1 + 2)) (center n)

private theorem nested_balls (n : ℕ) :
    Metric.closedBall (center (n + 1)) (radius (n + 1)) ⊆
      Metric.closedBall (center n) (radius n) := by
  apply Metric.closedBall_subset_closedBall'
  have hdist : dist (center (n + 1)) (center n) ≤ Real.pi / (2 * frequency (n + 1 + 2)) :=
    peakNear_dist (frequency_pos _) _
  have hindex : ((n + 1 : ℕ) : ℝ) + 3 = (n : ℝ) + 4 := by push_cast; ring
  have hscale := frequency_mul_radius (n + 1)
  rw [hindex, eq_div_iff (by positivity : (n : ℝ) + 4 ≠ 0)] at hscale
  have hspacing :
      Real.pi / (2 * frequency (n + 1 + 2)) = ((n : ℝ) + 4) / 2 * radius (n + 1) := by
    apply (div_eq_iff (mul_ne_zero two_ne_zero (frequency_pos _).ne')).mpr
    rw [← hscale]
    ring
  rw [hspacing] at hdist
  calc
    _ ≤ radius (n + 1) + ((n : ℝ) + 4) / 2 * radius (n + 1) := add_le_add le_rfl hdist
    _ = (((n : ℝ) + 6) / 2) * radius (n + 1) := by ring
    _ ≤ ((n : ℝ) + 3) * radius (n + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (radius_pos _).le
    _ = radius n := radius_succ n

-- A point in all the nested balls is simultaneously close to every peak from term 3 onward.
private theorem exists_small_deficits :
    ∃ x : ℝ, ∀ n : ℕ,
      Real.cos (frequency (n + 2) * x) ^ 2 ≤ (Real.pi / ((n : ℝ) + 3)) ^ 2 := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Metric.closedBall (center n) (radius n)) nested_balls
    (fun n => ⟨center n, Metric.mem_closedBall_self (radius_pos n).le⟩)
    (isCompact_closedBall _ _) (fun _ => Metric.isClosed_closedBall)
  refine ⟨x, fun n => ?_⟩
  have hx' : |x - center n| ≤ radius n := by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using Set.mem_iInter.mp hx n
  have habs := Real.abs_cos_sub_cos_le (frequency (n + 2) * x) (frequency (n + 2) * center n)
  rw [center_cos, sub_zero, ← mul_sub, abs_mul, abs_of_pos (frequency_pos _)] at habs
  apply sq_le_sq.mpr
  rw [abs_of_pos (by positivity : 0 < Real.pi / ((n : ℝ) + 3))]
  exact habs.trans
    ((mul_le_mul_of_nonneg_left hx' (frequency_pos _).le).trans_eq (frequency_mul_radius n))

private theorem square_step (u : ℝ) (hu : 0 < u) :
    (Real.pi / (u + 1)) ^ 2 ≤ Real.pi ^ 2 / u - Real.pi ^ 2 / (u + 1) := by
  have hu' : 0 < u + 1 := by linarith
  calc
    _ = Real.pi ^ 2 / ((u + 1) * (u + 1)) := by rw [div_pow, pow_two (u + 1)]
    _ ≤ Real.pi ^ 2 / (u * (u + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hu hu')
        (mul_le_mul_of_nonneg_right (by linarith) hu'.le)
    _ = _ := by
      field_simp [hu.ne', hu'.ne']
      ring

private theorem exists_connesSum_lower :
    ∃ x : ℝ, ∀ n : ℕ, (n : ℝ) - (2 + Real.pi ^ 2 / 2) ≤ connesSum n x := by
  obtain ⟨x, hx⟩ := exists_small_deficits
  have hlarge (m : ℕ) :
      (m : ℝ) + 2 - connesSum (m + 2) x ≤
        2 + Real.pi ^ 2 / 2 - Real.pi ^ 2 / ((m : ℝ) + 2) := by
    induction m with
    | zero =>
      simpa using (show (2 : ℝ) - connesSum 2 x ≤ 2 by linarith [connesSum_nonneg 2 x])
    | succ m ih =>
      have hstep := square_step ((m : ℝ) + 2) (by positivity)
      have hindex : (m : ℝ) + 2 + 1 = (m : ℝ) + 3 := by ring
      rw [hindex] at hstep
      have hdeficit := (hx m).trans hstep
      have htrig := Real.sin_sq_add_cos_sq (frequency (m + 2) * x)
      rw [show m.succ + 2 = (m + 2) + 1 by omega, connesSum_succ, Nat.cast_succ]
      rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
      linarith
  refine ⟨x, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, Nat.add_comm 2 m, Nat.cast_add, Nat.cast_ofNat]
    linarith [hlarge m, show 0 ≤ Real.pi ^ 2 / ((m : ℝ) + 2) by positivity]
  · have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    linarith [connesSum_nonneg n x, sq_nonneg Real.pi]

theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
  exact Or.inl ⟨fun n x => ⟨connesSum_nonneg n x, connesSum_upper n x⟩, exists_connesSum_lower⟩
