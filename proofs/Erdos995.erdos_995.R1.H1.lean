import OMAReductions.R_Erdos995_erdos_995_R1

/-!
Normalizes `f ∈ L²([0, 1])` by `M = (eLpNorm f 2 μ).toReal + 1 > 0` into the unit `L²`-ball,
compares `Nat.log 2 (Nat.log 2 N)` against `Real.log (Real.log N)` for `N ≥ 16`, and upgrades
the a.e. squared bound on `partialSum n (M⁻¹ • f) α` to `partialSum n f α =o[atTop] N * √(log log N)`.
-/

namespace OMA.R_Erdos995_erdos_995_R1

private lemma half_lt_log_two_995 : (1 : ℝ) / 2 < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp (1 / 2) < 2 := by
    by_contra hge
    push Not at hge
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at hlog

private lemma nat_loglog_le_real_loglog {N : ℕ} (hN : 16 ≤ N) :
    (Nat.log 2 (Nat.log 2 N) : ℝ) * (Real.log 2 / 2) ≤ Real.log (Real.log (N : ℝ)) := by
  have hlog2_n : 4 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hloglog_n : 2 ≤ Nat.log 2 (Nat.log 2 N) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hpow1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : 2 ^ Nat.log 2 (Nat.log 2 N) ≤ Nat.log 2 N :=
    Nat.pow_log_le_self 2 (by omega)
  have hlogn_ge : (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 N) - 1) ≤ Real.log (N : ℝ) := by
    have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N)
        (by exact_mod_cast hpow1 : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ))
      simpa [Real.log_pow] using h
    have h2 : ((2 : ℝ) ^ Nat.log 2 (Nat.log 2 N)) * ((1 : ℝ) / 2) ≤
        (Nat.log 2 N : ℝ) * Real.log 2 := by
      have hpow2_r : (2 : ℝ) ^ Nat.log 2 (Nat.log 2 N) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hpow2
      exact mul_le_mul hpow2_r half_lt_log_two_995.le (by norm_num) (Nat.cast_nonneg _)
    have h3 : (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 N) - 1) =
        ((2 : ℝ) ^ Nat.log 2 (Nat.log 2 N)) * ((1 : ℝ) / 2) := by
      conv_rhs => rw [show Nat.log 2 (Nat.log 2 N) = (Nat.log 2 (Nat.log 2 N) - 1) + 1 by omega,
        pow_succ]
      ring
    linarith
  have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 N) - 1))
    hlogn_ge
  rw [Real.log_pow] at h
  have hsub : ((Nat.log 2 (Nat.log 2 N) - 1 : ℕ) : ℝ) = (Nat.log 2 (Nat.log 2 N) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.log 2 (Nat.log 2 N)), Nat.cast_one]
  rw [hsub] at h
  have hge2 : (2 : ℝ) ≤ (Nat.log 2 (Nat.log 2 N) : ℝ) := by exact_mod_cast hloglog_n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end OMA.R_Erdos995_erdos_995_R1

theorem OMA.solution : OMA.R_Erdos995_erdos_995_R1.H1 := by
  intro h2 n hn f hf hint
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  set M : ℝ := (MeasureTheory.eLpNorm f 2 μ).toReal + 1 with hM_def
  have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun x => M⁻¹ * f x
  have hg_mem : MeasureTheory.MemLp g 2 μ := hf.const_mul M⁻¹
  have hg_norm : MeasureTheory.eLpNorm g 2 μ ≤ 1 := by
    have hsmul : g = M⁻¹ • f := rfl
    rw [hsmul, MeasureTheory.eLpNorm_const_smul]
    have hfin : MeasureTheory.eLpNorm f 2 μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
    have hnorm_eq : ‖M⁻¹‖ₑ = ENNReal.ofReal M⁻¹ := by
      rw [Real.enorm_eq_ofReal (inv_nonneg.mpr hM_pos.le)]
    rw [hnorm_eq, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [inv_mul_eq_div, div_le_one hM_pos]
    linarith
  have hg_int : ∫ x in (0 : ℝ)..1, g x = 0 := by
    change ∫ x in (0 : ℝ)..1, M⁻¹ * f x = 0
    rw [intervalIntegral.integral_const_mul, hint, mul_zero]
  have hg_ae := h2 n hn g hg_mem hg_norm hg_int
  filter_upwards [hg_ae] with α hα
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := Nat.ceil (M * Real.sqrt (2 / Real.log 2) / c) + 1 with hK_def
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge : M * Real.sqrt (2 / Real.log 2) / c ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK_mul : M * Real.sqrt (2 / Real.log 2) ≤ (K : ℝ) * c :=
    (div_le_iff₀ hc).mp hK_ge
  obtain ⟨N₀, hN₀⟩ := hα K hK1
  refine Filter.eventually_atTop.mpr ⟨max N₀ 16, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hps_g : Erdos995.partialSum n g α N = M⁻¹ * Erdos995.partialSum n f α N := by
    unfold Erdos995.partialSum
    rw [Finset.mul_sum]
  have hbound_g := hN₀ N hN0
  rw [hps_g, mul_pow] at hbound_g
  have hbound_f : (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 ≤
      M ^ 2 * ((N : ℝ) ^ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbound_g (sq_nonneg M)
    have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'
    have hlhs : M ^ 2 * ((K : ℝ) ^ 2 * ((M⁻¹) ^ 2 * (Erdos995.partialSum n f α N) ^ 2)) =
        (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 := by
      rw [inv_pow]
      field_simp
    linarith
  have hll := OMA.R_Erdos995_erdos_995_R1.nat_loglog_le_real_loglog hN16
  have hll_le : (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ (2 / Real.log 2) * Real.log (Real.log (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hll (show 0 ≤ 2 / Real.log 2 by positivity)
    have hsimp : (Nat.log 2 (Nat.log 2 N) : ℝ) * (Real.log 2 / 2) * (2 / Real.log 2) =
        (Nat.log 2 (Nat.log 2 N) : ℝ) := by field_simp
    linarith
  have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have : 0 ≤ (Nat.log 2 (Nat.log 2 N) : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  have hsq_final : ((K : ℝ) * |Erdos995.partialSum n f α N|) ^ 2 ≤
      ((K : ℝ) * (c * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))))) ^ 2 := by
    have h1 : ((K : ℝ) * |Erdos995.partialSum n f α N|) ^ 2 =
        (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 := by
      rw [mul_pow, sq_abs]
    have h2' : M ^ 2 * (2 / Real.log 2) ≤ ((K : ℝ) * c) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hK_mul 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have h3 : ((K : ℝ) * (c * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))))) ^ 2 =
        ((K : ℝ) * c) ^ 2 * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hll_nn]
      ring
    rw [h1, h3]
    calc (K : ℝ) ^ 2 * (Erdos995.partialSum n f α N) ^ 2
        ≤ M ^ 2 * ((N : ℝ) ^ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ)) := hbound_f
      _ ≤ M ^ 2 * ((N : ℝ) ^ 2 * ((2 / Real.log 2) * Real.log (Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll_le (sq_nonneg _)) (sq_nonneg M)
      _ = (M ^ 2 * (2 / Real.log 2)) * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) := by ring
      _ ≤ ((K : ℝ) * c) ^ 2 * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_right h2' (mul_nonneg (sq_nonneg _) hll_nn)
  have habs_le : (K : ℝ) * |Erdos995.partialSum n f α N| ≤
      (K : ℝ) * (c * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))) := by
    have h := Real.sqrt_le_sqrt hsq_final
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    exact h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact le_of_mul_le_mul_left habs_le hK_pos
