import OMAStatements.S_mo_313766
import Mathlib

open OMA.S_mo_313766 MeasureTheory Filter

private def constSeq (b : Fin 2) : ShiftSpace := fun _ => b

private lemma shift_iterate_const (b : Fin 2) (k : ℕ) :
    shift^[k] (constSeq b) = constSeq b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private lemma not_forall_pow_le_of_one_lt {b C : ℝ} (hb : 1 < b) :
    ¬ ∀ n : ℕ, 1 ≤ n → b ^ n ≤ C := by
  intro h
  have ht : 0 < b - 1 := sub_pos.mpr hb
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (b - 1))
  have h1 : C < ((N + 1 : ℕ) : ℝ) * (b - 1) := by
    have hNC : C < (N : ℝ) * (b - 1) := (div_lt_iff₀ ht).mp hN
    push_cast
    nlinarith
  have h2 : 1 + ((N + 1 : ℕ) : ℝ) * (b - 1) ≤ (1 + (b - 1)) ^ (N + 1) :=
    one_add_mul_le_pow (by linarith) (N + 1)
  have h3 : (1 + (b - 1)) ^ (N + 1) = b ^ (N + 1) := by ring
  have h4 := h (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
  linarith

private lemma eq_one_of_pow_bounded {a C : ℝ} (hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → C⁻¹ ≤ a ^ n ∧ a ^ n ≤ C) : a = 1 := by
  have ha_pos : 0 < a := by
    have h1 := (h 1 le_rfl).1
    rw [pow_one] at h1
    exact lt_of_lt_of_le (inv_pos.mpr hC) h1
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · exfalso
    have ha_inv : 1 < a⁻¹ := one_lt_inv₀ ha_pos |>.mpr hlt
    refine not_forall_pow_le_of_one_lt (C := C) ha_inv ?_
    intro n hn
    rw [inv_pow]
    have h1 := (h n hn).1
    have h2 : (a ^ n)⁻¹ ≤ (C⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hC) h1
    rwa [inv_inv] at h2
  · exact heq
  · exfalso
    exact not_forall_pow_le_of_one_lt hgt (fun n hn => (h n hn).2)

private lemma bernoulli_gibbs_param {f : ShiftSpace → ℝ} {μ : Measure ShiftSpace} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ (x : ShiftSpace) (n : ℕ),
      μ (cylinder x n) = ENNReal.ofReal (∏ k ∈ Finset.range n, if x k = 0 then p else 1 - p))
    (hg : IsGibbsMeasure f μ) :
    p = Real.exp (f (constSeq 0)) / (Real.exp (f (constSeq 0)) + Real.exp (f (constSeq 1))) := by
  obtain ⟨C, P, hC, hgibbs⟩ := hg
  have hp0 : p = Real.exp (f (constSeq 0) - P) := by
    have hpow : ∀ n : ℕ, 1 ≤ n →
        C⁻¹ ≤ (p / Real.exp (f (constSeq 0) - P)) ^ n ∧
        (p / Real.exp (f (constSeq 0) - P)) ^ n ≤ C := by
      intro n hn
      have hg0 := hgibbs (constSeq 0) n hn
      have hmeas : (μ (cylinder (constSeq 0) n)).toReal = p ^ n := by
        rw [hμ (constSeq 0) n]
        simp only [constSeq, ↓reduceIte, Finset.prod_const, Finset.card_range]
        exact ENNReal.toReal_ofReal (pow_nonneg hp.1 n)
      have hsum : ∑ k ∈ Finset.range n, f (shift^[k] (constSeq 0)) = (n : ℝ) * f (constSeq 0) := by
        simp [shift_iterate_const]
      have hexp : Real.exp (-(n : ℝ) * P + ∑ k ∈ Finset.range n, f (shift^[k] (constSeq 0))) =
          (Real.exp (f (constSeq 0) - P)) ^ n := by
        rw [hsum, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hmeas, hexp, ← div_pow] at hg0
      exact hg0
    have hdiv := eq_one_of_pow_bounded hC hpow
    exact (div_eq_one_iff_eq (Real.exp_ne_zero _)).mp hdiv
  have hp1 : 1 - p = Real.exp (f (constSeq 1) - P) := by
    have hpow : ∀ n : ℕ, 1 ≤ n →
        C⁻¹ ≤ ((1 - p) / Real.exp (f (constSeq 1) - P)) ^ n ∧
        ((1 - p) / Real.exp (f (constSeq 1) - P)) ^ n ≤ C := by
      intro n hn
      have hg1 := hgibbs (constSeq 1) n hn
      have hmeas : (μ (cylinder (constSeq 1) n)).toReal = (1 - p) ^ n := by
        rw [hμ (constSeq 1) n]
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [constSeq, hne, ↓reduceIte, Finset.prod_const, Finset.card_range]
        exact ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp.2) n)
      have hsum : ∑ k ∈ Finset.range n, f (shift^[k] (constSeq 1)) = (n : ℝ) * f (constSeq 1) := by
        simp [shift_iterate_const]
      have hexp : Real.exp (-(n : ℝ) * P + ∑ k ∈ Finset.range n, f (shift^[k] (constSeq 1))) =
          (Real.exp (f (constSeq 1) - P)) ^ n := by
        rw [hsum, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hmeas, hexp, ← div_pow] at hg1
      exact hg1
    have hdiv := eq_one_of_pow_bounded hC hpow
    exact (div_eq_one_iff_eq (Real.exp_ne_zero _)).mp hdiv
  rw [Real.exp_sub] at hp0 hp1
  have hP : Real.exp P = Real.exp (f (constSeq 0)) + Real.exp (f (constSeq 1)) := by
    have hsum : Real.exp (f (constSeq 0)) / Real.exp P +
        Real.exp (f (constSeq 1)) / Real.exp P = 1 := by linarith
    rw [← add_div, div_eq_one_iff_eq (Real.exp_ne_zero P)] at hsum
    exact hsum.symm
  rw [hp0, hP]

private def bernoulliWeight (p : ℝ) (b : Fin 2) : ℝ :=
  if b = 0 then p else 1 - p

private lemma bernoulliWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Fin 2) :
    0 ≤ bernoulliWeight p b := by
  unfold bernoulliWeight
  split_ifs
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

private lemma sum_bernoulliWeight (p : ℝ) :
    ∑ b : Fin 2, bernoulliWeight p b = 1 := by
  rw [Fin.sum_univ_two]
  simp [bernoulliWeight]

private lemma sum_bernoulliWeight_prod (p : ℝ) (n : ℕ) :
    ∑ w : Fin n → Fin 2, ∏ k : Fin n, bernoulliWeight p (w k) = 1 := by
  rw [← Fintype.prod_sum]
  simp_rw [sum_bernoulliWeight]
  simp

private lemma negMulLog_mul (a b : ℝ) :
    Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
  unfold Real.negMulLog
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [Real.log_mul ha hb]
      ring

private lemma sum_negMulLog_bernoulli_prod (p : ℝ) (n : ℕ) :
    ∑ w : Fin n → Fin 2, Real.negMulLog (∏ k : Fin n, bernoulliWeight p (w k)) =
      (n : ℝ) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
  induction n with
  | zero =>
    simp [Real.negMulLog_one]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (b : Fin 2) (w : Fin n → Fin 2),
        Real.negMulLog (∏ k : Fin (n + 1), bernoulliWeight p (Fin.cons (α := fun _ => Fin 2) b w k)) =
          (∏ k : Fin n, bernoulliWeight p (w k)) * Real.negMulLog (bernoulliWeight p b) +
          bernoulliWeight p b * Real.negMulLog (∏ k : Fin n, bernoulliWeight p (w k)) := by
      intro b w
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact negMulLog_mul _ _
    simp_rw [Fin.consEquiv_apply, hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_bernoulliWeight_prod, ih, one_mul]
    rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]
    rw [Fin.sum_univ_two]
    simp only [bernoulliWeight, ↓reduceIte, Fin.isValue, one_ne_zero, Nat.cast_add, Nat.cast_one]
    ring

private lemma bernoulli_ksEntropy {μ : Measure ShiftSpace} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ (x : ShiftSpace) (n : ℕ),
      μ (OMA.S_mo_313766.cylinder x n) =
        ENNReal.ofReal (∏ k ∈ Finset.range n, if x k = 0 then p else 1 - p)) :
    ksEntropy μ = Real.negMulLog p + Real.negMulLog (1 - p) := by
  have hword : ∀ (n : ℕ) (w : Fin n → Fin 2),
      (μ (wordCylinder w)).toReal = ∏ k : Fin n, bernoulliWeight p (w k) := by
    intro n w
    let ext : ShiftSpace := fun k => if hk : k < n then w ⟨k, hk⟩ else 0
    have hcyl : wordCylinder w = OMA.S_mo_313766.cylinder ext n := by
      ext y
      simp only [wordCylinder, OMA.S_mo_313766.cylinder, Set.mem_ofPred_eq, ext]
      constructor
      · intro hy k hk
        simpa [hk] using hy ⟨k, hk⟩
      · intro hy k
        simpa [k.isLt] using hy k.val k.isLt
    rw [hcyl, hμ ext n]
    have hprod : (∏ k ∈ Finset.range n, if ext k = 0 then p else 1 - p) =
        ∏ k : Fin n, bernoulliWeight p (w k) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => if ext k = 0 then p else 1 - p)]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [ext, k.isLt, bernoulliWeight]
    rw [hprod]
    exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => bernoulliWeight_nonneg hp (w k))
  have hcylEnt : ∀ n : ℕ, cylinderEntropy μ n =
      (n : ℝ) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
    intro n
    unfold cylinderEntropy
    simp_rw [hword n]
    exact sum_negMulLog_bernoulli_prod p n
  have htend : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * cylinderEntropy μ n)
      atTop (nhds (Real.negMulLog p + Real.negMulLog (1 - p))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hcylEnt n]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  exact htend.limUnder_eq

private lemma shiftDist_nonneg {θ : ℝ} (hθ0 : 0 < θ) (x y : ShiftSpace) :
    0 ≤ shiftDist θ x y := by
  unfold shiftDist
  split_ifs
  · exact pow_nonneg hθ0.le _
  · exact le_rfl

private lemma shiftDist_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x y : ShiftSpace) :
    shiftDist θ x y ≤ 1 := by
  unfold shiftDist
  split_ifs
  · exact pow_le_one₀ hθ0.le hθ1.le
  · exact zero_le_one

private lemma isHolder_sub {θ α : ℝ} {f g : ShiftSpace → ℝ}
    (hf : IsHolder θ α f) (hg : IsHolder θ α g) : IsHolder θ α (f - g) := by
  obtain ⟨Lf, hLf, hff⟩ := hf
  obtain ⟨Lg, hLg, hgg⟩ := hg
  refine ⟨Lf + Lg, add_nonneg hLf hLg, fun x y => ?_⟩
  have h1 : |(f - g) x - (f - g) y| = |(f x - f y) - (g x - g y)| := by
    simp only [Pi.sub_apply]
    ring_nf
  rw [h1]
  calc |(f x - f y) - (g x - g y)|
      ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ ≤ Lf * (shiftDist θ x y) ^ α + Lg * (shiftDist θ x y) ^ α := add_le_add (hff x y) (hgg x y)
    _ = (Lf + Lg) * (shiftDist θ x y) ^ α := by ring

private lemma abs_le_holderNorm {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α)
    {h : ShiftSpace → ℝ} (hh : IsHolder θ α h) (x : ShiftSpace) :
    |h x| ≤ holderNorm θ α h := by
  obtain ⟨L, hL, hLip⟩ := hh
  have hbdd : BddAbove (Set.range fun y : ShiftSpace => |h y|) := by
    refine ⟨|h (constSeq 0)| + L, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hdist : (shiftDist θ y (constSeq 0)) ^ α ≤ 1 :=
      Real.rpow_le_one (shiftDist_nonneg hθ0 y (constSeq 0))
        (shiftDist_le_one hθ0 hθ1 y (constSeq 0)) hα.le
    have hdiff : |h y - h (constSeq 0)| ≤ L :=
      (hLip y (constSeq 0)).trans (by nlinarith)
    have htri : |h y| ≤ |h y - h (constSeq 0)| + |h (constSeq 0)| := by
      simpa [sub_add_cancel] using abs_add_le (h y - h (constSeq 0)) (h (constSeq 0))
    linarith
  have hsup : |h x| ≤ supNorm h := le_csSup hbdd ⟨x, rfl⟩
  have hsemi : 0 ≤ holderSeminorm θ α h := by
    apply Real.sSup_nonneg
    rintro r ⟨u, v, _, rfl⟩
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (shiftDist_nonneg hθ0 u v) α)
  unfold holderNorm
  linarith

private noncomputable def bernoulliEntropyOfValues (uv : ℝ × ℝ) : ℝ :=
  let p := Real.exp uv.1 / (Real.exp uv.1 + Real.exp uv.2)
  Real.negMulLog p + Real.negMulLog (1 - p)

private lemma continuous_bernoulliEntropyOfValues : Continuous bernoulliEntropyOfValues := by
  unfold bernoulliEntropyOfValues
  have hp : Continuous (fun uv : ℝ × ℝ => Real.exp uv.1 / (Real.exp uv.1 + Real.exp uv.2)) := by
    refine (Real.continuous_exp.comp continuous_fst).div
      ((Real.continuous_exp.comp continuous_fst).add (Real.continuous_exp.comp continuous_snd))
      fun uv => ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  exact (Real.continuous_negMulLog.comp hp).add
    (Real.continuous_negMulLog.comp (continuous_const.sub hp))

theorem OMA.solution : type_of% @OMA.S_mo_313766.main := by
  intro θ hθ0 hθ1 α hα f μ hf hμ_bern hμ_gibbs ε hε
  obtain ⟨_, p, hp_mem, hp_meas⟩ := hμ_bern
  have hp_eq := bernoulli_gibbs_param hp_mem hp_meas hμ_gibbs
  have hμ_ent : ksEntropy μ = bernoulliEntropyOfValues (f (constSeq 0), f (constSeq 1)) := by
    rw [bernoulli_ksEntropy hp_mem hp_meas, bernoulliEntropyOfValues, hp_eq]
  have hcont := Metric.continuousAt_iff.mp
    (continuous_bernoulliEntropyOfValues.continuousAt (x := (f (constSeq 0), f (constSeq 1)))) ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := hcont
  refine ⟨δ, hδ, fun g ν hg hν_bern hν_gibbs hnorm => ?_⟩
  obtain ⟨_, q, hq_mem, hq_meas⟩ := hν_bern
  have hq_eq := bernoulli_gibbs_param hq_mem hq_meas hν_gibbs
  have hν_ent : ksEntropy ν = bernoulliEntropyOfValues (g (constSeq 0), g (constSeq 1)) := by
    rw [bernoulli_ksEntropy hq_mem hq_meas, bernoulliEntropyOfValues, hq_eq]
  have hsub := isHolder_sub hf hg
  have hd0 : |g (constSeq 0) - f (constSeq 0)| < δ := by
    rw [abs_sub_comm]
    exact (abs_le_holderNorm hθ0 hθ1 hα hsub (constSeq 0)).trans_lt hnorm
  have hd1 : |g (constSeq 1) - f (constSeq 1)| < δ := by
    rw [abs_sub_comm]
    exact (abs_le_holderNorm hθ0 hθ1 hα hsub (constSeq 1)).trans_lt hnorm
  have hdist : dist (g (constSeq 0), g (constSeq 1)) (f (constSeq 0), f (constSeq 1)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hd0 hd1
  rw [hν_ent, hμ_ent]
  simpa [Real.dist_eq] using hδ_prop hdist
