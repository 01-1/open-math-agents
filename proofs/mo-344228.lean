import OMAStatements.S_mo_344228

open OMA.S_mo_344228
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace OMA.P_mo_344228

private def v (n : ℕ) : Fin 2 → ℝ := ![(n : ℝ) ^ 2, -((n : ℝ) ^ 2)]

private noncomputable def μTerm (n : ℕ) : Measure (Fin 2 → ℝ) :=
  ((2 : ℝ≥0∞)⁻¹ ^ (n + 2)) • (Measure.dirac (v n) + Measure.dirac (-v n))

private noncomputable def μ0 : Measure (Fin 2 → ℝ) :=
  Measure.sum μTerm

private lemma two_inv_pow_ne_top (k : ℕ) : ((2 : ℝ≥0∞)⁻¹ ^ k) ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))

private lemma isProbabilityMeasure_μ0 : IsProbabilityMeasure μ0 := by
  constructor
  rw [μ0, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ, μTerm n Set.univ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    intro n
    simp only [μTerm, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, pow_succ, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  simp_rw [hterm, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num))]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (ENNReal.inv_ne_top.mpr (by norm_num))]

private lemma sq_le_sixteen_mul_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> norm_num
    · have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (not_lt.mp hk)
      have hstep : ((k : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
      calc ((k + 1 : ℕ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ k) := by nlinarith
        _ = 16 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma integrable_μTerm (n : ℕ) (r : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ => x r) (μTerm n) := by
  have h1 : Integrable (fun x : Fin 2 → ℝ => x r) (Measure.dirac (v n)) :=
    integrable_dirac (by simp)
  have h2 : Integrable (fun x : Fin 2 → ℝ => x r) (Measure.dirac (-v n)) :=
    integrable_dirac (by simp)
  exact (h1.add_measure h2).smul_measure (two_inv_pow_ne_top (n + 2))

private lemma integral_norm_μTerm (n : ℕ) (r : Fin 2) :
    ∫ x, ‖x r‖ ∂μTerm n = (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by
  have h1 : Integrable (fun x : Fin 2 → ℝ => ‖x r‖) (Measure.dirac (v n)) :=
    integrable_dirac (by simp)
  have h2 : Integrable (fun x : Fin 2 → ℝ => ‖x r‖) (Measure.dirac (-v n)) :=
    integrable_dirac (by simp)
  rw [μTerm, integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac]
  have hvr : ‖v n r‖ = (n : ℝ) ^ 2 := by
    fin_cases r <;> simp [v]
  have hnegvr : ‖(-v n) r‖ = (n : ℝ) ^ 2 := by
    simp [Pi.neg_apply, hvr]
  rw [hvr, hnegvr, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [smul_eq_mul, pow_succ]
  ring

private lemma integrable_and_mean_zero (r : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ => x r) μ0 ∧ (∫ x, x r ∂μ0) = 0 := by
  have hsumm : Summable (fun n : ℕ => ∫ x, ‖x r‖ ∂μTerm n) := by
    simp_rw [integral_norm_μTerm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 8)
    have hsq := sq_le_sixteen_mul_pow n
    calc (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2
        ≤ (1 / 2 : ℝ) ^ (n + 1) * (16 * (3 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * ((1 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) := by
          rw [pow_succ]
          ring
      _ = 8 * (3 / 4 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
  have hint : Integrable (fun x : Fin 2 → ℝ => x r) μ0 :=
    integrable_sum_measure (fun n => integrable_μTerm n r) hsumm
  refine ⟨hint, ?_⟩
  rw [μ0, integral_sum_measure hint]
  have hzero : ∀ n : ℕ, ∫ x, x r ∂μTerm n = 0 := by
    intro n
    have h1 : Integrable (fun x : Fin 2 → ℝ => x r) (Measure.dirac (v n)) :=
      integrable_dirac (by simp)
    have h2 : Integrable (fun x : Fin 2 → ℝ => x r) (Measure.dirac (-v n)) :=
      integrable_dirac (by simp)
    rw [μTerm, integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac]
    simp [Pi.neg_apply]
  simp [hzero]

private lemma sixteen_mul_le_two_pow {j : ℕ} (hj : 7 ≤ j) : 16 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 16 ≤ 2 ^ k := by
      have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    rw [pow_succ]
    omega

private lemma le_four_pow (n : ℕ) : n ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    rw [pow_succ]
    omega

private lemma position_step {d m : ℕ} (x : Fin m → Fin d → ℝ) (i : Fin m) (r : Fin d) :
    position x (i.val + 1) r - position x i.val r = x i r := by
  unfold position
  have hsub : (Finset.univ.filter fun t : Fin m => t.val < i.val + 1) =
      insert i (Finset.univ.filter fun t : Fin m => t.val < i.val) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ (Finset.univ.filter fun t : Fin m => t.val < i.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem]
  ring

end OMA.P_mo_344228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro hmain
  have : IsProbabilityMeasure OMA.P_mo_344228.μ0 := OMA.P_mo_344228.isProbabilityMeasure_μ0
  obtain ⟨C, hC, M, hM⟩ := hmain 2 (by norm_num) OMA.P_mo_344228.μ0
    OMA.P_mo_344228.isProbabilityMeasure_μ0 OMA.P_mo_344228.integrable_and_mean_zero
  let j : ℕ := max 7 (max M (Nat.ceil (2 * C * Real.log 4) + 1))
  have hj7 : 7 ≤ j := le_max_left _ _
  have hjM : M ≤ j := (le_max_left _ _).trans (le_max_right _ _)
  have hjC : 2 * C * Real.log 4 < (j : ℝ) := by
    have h1 : Nat.ceil (2 * C * Real.log 4) + 1 ≤ j :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (Nat.ceil (2 * C * Real.log 4) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * C * Real.log 4)]
  let m : ℕ := 4 ^ j
  have hm1 : 1 < m := by
    have : 4 ^ 7 ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj7
    dsimp [m]; omega
  have hmM : M ≤ m := hjM.trans (OMA.P_mo_344228.le_four_pow j)
  obtain ⟨k, hk, hprob⟩ := hM m hm1 hmM
  let S : Set (Fin 2 → ℝ) := {x | x 0 + x 1 = 0}
  have hSmeas : MeasurableSet S :=
    isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const |>.measurableSet
  have hμS_compl : OMA.P_mo_344228.μ0 Sᶜ = 0 := by
    rw [OMA.P_mo_344228.μ0, Measure.sum_apply _ hSmeas.compl]
    have hterm0 : ∀ n : ℕ, OMA.P_mo_344228.μTerm n Sᶜ = 0 := by
      intro n
      have hvS : OMA.P_mo_344228.v n ∈ S := by simp [S, OMA.P_mo_344228.v]
      have hnegvS : -OMA.P_mo_344228.v n ∈ S := by simp [S, OMA.P_mo_344228.v]
      simp [OMA.P_mo_344228.μTerm, Measure.dirac_apply' _ hSmeas.compl, hvS, hnegvS]
    simp [hterm0]
  have hμS : OMA.P_mo_344228.μ0 S = 1 := by
    have hadd := measure_add_measure_compl hSmeas (μ := OMA.P_mo_344228.μ0)
    rw [hμS_compl, add_zero, measure_univ] at hadd
    exact hadd
  let P : Measure (Fin m → Fin 2 → ℝ) := Measure.pi (fun _ : Fin m => OMA.P_mo_344228.μ0)
  let Sbox : Set (Fin m → Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin m => S)
  have hSbox_meas : MeasurableSet Sbox := MeasurableSet.univ_pi (fun _ => hSmeas)
  have hPSbox : P Sbox = 1 := by
    rw [Measure.pi_pi]
    simp [hμS]
  have hPSbox_compl : P Sboxᶜ = 0 := by
    have hadd := measure_add_measure_compl hSbox_meas (μ := P)
    rw [hPSbox, measure_univ] at hadd
    have hne : (1 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have := (ENNReal.add_right_inj hne).mp (by simpa using hadd)
    exact this
  let vj := OMA.P_mo_344228.v j
  have hsub : stays k ∩ Sbox ⊆ Set.univ.pi (fun _ : Fin m => ({vj}ᶜ : Set (Fin 2 → ℝ))) := by
    intro x ⟨hxstays, hxS⟩ i _ hxeq
    have hpos_sum : ∀ s : ℕ, position x s 0 + position x s 1 = 0 := by
      intro s
      unfold position
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun t _ => hxS t trivial
    have hpos_abs : ∀ s : ℕ, s ≤ m → |position x s 0| ≤ C * Real.log (m : ℝ) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        have h0 : position x 0 0 = 0 := by simp [position]
        rw [h0, abs_zero]
        have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1.le)
        exact mul_nonneg hC.le hlog
      · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
        have h0 : position x s 0 ≤ C * Real.log (m : ℝ) :=
          (hxstays s hspos hs 0).trans (hk 0).2
        have h1 : position x s 1 ≤ C * Real.log (m : ℝ) :=
          (hxstays s hspos hs 1).trans (hk 1).2
        have hneg : -(C * Real.log (m : ℝ)) ≤ position x s 0 := by
          linarith [hpos_sum s]
        exact abs_le.mpr ⟨hneg, h0⟩
    have hstep : x i 0 = position x (i.val + 1) 0 - position x i.val 0 :=
      (OMA.P_mo_344228.position_step x i 0).symm
    have hbound : |x i 0| ≤ 2 * C * Real.log (m : ℝ) := by
      rw [hstep]
      have h1 := hpos_abs (i.val + 1) i.isLt
      have h2 := hpos_abs i.val i.isLt.le
      calc |position x (i.val + 1) 0 - position x i.val 0|
          ≤ |position x (i.val + 1) 0| + |position x i.val 0| := abs_sub _ _
        _ ≤ C * Real.log (m : ℝ) + C * Real.log (m : ℝ) := add_le_add h1 h2
        _ = 2 * C * Real.log (m : ℝ) := by ring
    have hlogm : Real.log (m : ℝ) = (j : ℝ) * Real.log 4 := by
      dsimp [m]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlt : 2 * C * Real.log (m : ℝ) < (j : ℝ) ^ 2 := by
      rw [hlogm]
      have : (2 * C * Real.log 4) * (j : ℝ) < (j : ℝ) * (j : ℝ) :=
        mul_lt_mul_of_pos_right hjC hjpos
      nlinarith
    have hxi0 : |x i 0| = (j : ℝ) ^ 2 := by
      rw [hxeq]
      simp [vj, OMA.P_mo_344228.v]
    linarith
  have hμvj_ge : (2 : ℝ≥0∞)⁻¹ ^ (j + 2) ≤ OMA.P_mo_344228.μ0 {vj} := by
    have hle : OMA.P_mo_344228.μTerm j {vj} ≤ OMA.P_mo_344228.μ0 {vj} :=
      Measure.le_sum OMA.P_mo_344228.μTerm j {vj}
    refine le_trans ?_ hle
    simp only [OMA.P_mo_344228.μTerm, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton vj), smul_eq_mul]
    have h1 : Set.indicator {vj} (1 : (Fin 2 → ℝ) → ℝ≥0∞) (OMA.P_mo_344228.v j) = 1 :=
      Set.indicator_of_mem (Set.mem_singleton vj) _
    rw [h1]
    calc (2 : ℝ≥0∞)⁻¹ ^ (j + 2)
        = (2 : ℝ≥0∞)⁻¹ ^ (j + 2) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (j + 2) * (1 + Set.indicator {vj} 1 (-OMA.P_mo_344228.v j)) :=
          mul_le_mul_of_nonneg_left le_self_add zero_le
  have hμvj_compl_le : OMA.P_mo_344228.μ0 {vj}ᶜ ≤ 1 - (2 : ℝ≥0∞)⁻¹ ^ (j + 2) := by
    have h1 : OMA.P_mo_344228.μ0 {vj}ᶜ = 1 - OMA.P_mo_344228.μ0 {vj} := by
      rw [measure_compl (MeasurableSet.singleton vj) (measure_ne_top _ _), measure_univ]
    rw [h1]
    exact tsub_le_tsub_left hμvj_ge 1
  have hPstays_le : P (stays k) ≤ (1 - (2 : ℝ≥0∞)⁻¹ ^ (j + 2)) ^ m := by
    have h1 : P (stays k) ≤ P (stays k ∩ Sbox) + P Sboxᶜ := by
      calc P (stays k) ≤ P (stays k ∩ Sbox ∪ Sboxᶜ) :=
            measure_mono (fun x hx => by by_cases h : x ∈ Sbox <;> simp [hx, h])
        _ ≤ P (stays k ∩ Sbox) + P Sboxᶜ := measure_union_le _ _
    rw [hPSbox_compl, add_zero] at h1
    have h2 : P (stays k ∩ Sbox) ≤ P (Set.univ.pi (fun _ : Fin m => ({vj}ᶜ : Set (Fin 2 → ℝ)))) :=
      measure_mono hsub
    rw [Measure.pi_pi] at h2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact h1.trans (h2.trans (pow_le_pow_left' hμvj_compl_le m))
  have hreal_le : P.real (stays k) ≤ (1 - (2 : ℝ)⁻¹ ^ (j + 2)) ^ m := by
    rw [Measure.real]
    have hne : (1 - (2 : ℝ≥0∞)⁻¹ ^ (j + 2)) ^ m ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.sub_ne_top (by norm_num))
    have hto := ENNReal.toReal_mono hne hPstays_le
    refine hto.trans_eq ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le]
    · simp [ENNReal.toReal_pow]
    · exact pow_le_one' (by norm_num) _
    · norm_num
  have hbase_nonneg : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 2) := by
    have : (2 : ℝ)⁻¹ ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hpow_exp : (1 - (2 : ℝ)⁻¹ ^ (j + 2)) ^ m ≤ Real.exp (-((2 : ℝ) ^ j / 4)) := by
    have h1 : 1 - (2 : ℝ)⁻¹ ^ (j + 2) ≤ Real.exp (-((2 : ℝ)⁻¹ ^ (j + 2))) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ (j + 2)))]
    calc (1 - (2 : ℝ)⁻¹ ^ (j + 2)) ^ m
        ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ (j + 2)))) ^ m := pow_le_pow_left₀ hbase_nonneg h1 m
      _ = Real.exp ((m : ℝ) * (-((2 : ℝ)⁻¹ ^ (j + 2)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-((2 : ℝ) ^ j / 4)) := by
          congr 1
          dsimp [m]
          rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
            pow_add, inv_pow, inv_pow]
          have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2j]
  have hexp_lt : Real.exp (-((2 : ℝ) ^ j / 4)) < 1 / (m : ℝ) ^ 2 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h4j_le : (4 * j : ℝ) ≤ (2 : ℝ) ^ j / 4 := by
      have h16 : (16 * j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast OMA.P_mo_344228.sixteen_mul_le_two_pow hj7
      linarith
    have hm2_lt : (m : ℝ) ^ 2 < Real.exp ((2 : ℝ) ^ j / 4) := by
      have hm2_eq : (m : ℝ) ^ 2 = (2 : ℝ) ^ (4 * j) := by
        dsimp [m]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      have hpos4j : 0 < 4 * j := by omega
      calc (m : ℝ) ^ 2 = (2 : ℝ) ^ (4 * j) := hm2_eq
        _ < (Real.exp 1) ^ (4 * j) := pow_lt_pow_left₀ h2lt (by norm_num) hpos4j.ne'
        _ = Real.exp (4 * j : ℝ) := by
            rw [← Real.exp_nat_mul]
            push_cast
            ring_nf
        _ ≤ Real.exp ((2 : ℝ) ^ j / 4) := Real.exp_le_exp.mpr h4j_le
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by positivity) hm2_lt
  linarith
