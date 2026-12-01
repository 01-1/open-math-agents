import OMAStatements.S_mo_441409

open MeasureTheory ProbabilityTheory
open scoped NNReal


open OMA.S_mo_441409

private theorem bernsteinMono (K t v w : ℝ) (hK : 0 < K) (ht : 0 < t)
    (hv : 0 ≤ v) (hvw : v ≤ w) : bernsteinBound K t v ≤ bernsteinBound K t w := by
  unfold bernsteinBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_441409.main := by
  classical
  intro Ω D _ _ μ _ ν _ n m K t η hm hK ht hη X Y hY hInd hbound hmean
  dsimp only
  intro hbernstein
  let v : Fin n → ℝ := fun i => ∫ ω, (X i ω) ^ 2 ∂μ
  let p : ℝ := μ.real {ω | t ≤ |∑ i, X i ω|}
  change p ≤ bernsteinBound K t (∑ i, v i) at hbernstein
  change ν.real {d | bernsteinBound K t (empirical Y d + η) < p} ≤ _
  let Z : Fin n × Fin m → D → ℝ := fun j d => v j.1 - (Y j d) ^ 2
  have hZ : iIndepFun Z ν :=
    hInd.comp (fun j x => v j.1 - x ^ 2) (fun _ => measurable_const.sub (measurable_id.pow_const 2))
  let c : ℝ≥0 := (‖K ^ 2‖₊ / 2) ^ 2
  have hSub (j : Fin n × Fin m) :
      HasSubgaussianMGF (Z j) c ν := by
    have hmeas : AEMeasurable (fun d => -(Y j d) ^ 2) ν := ((hY j).pow_const 2).neg.aemeasurable
    have hb : ∀ᵐ d ∂ν, -(Y j d) ^ 2 ∈ Set.Icc (-(K ^ 2)) 0 := by
      filter_upwards [] with d
      have hsq : (Y j d) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound j d) _
      exact ⟨neg_le_neg hsq, neg_nonpos.mpr (sq_nonneg _)⟩
    have h := hasSubgaussianMGF_of_mem_Icc hmeas hb
    have hInt : (∫ d, -(Y j d) ^ 2 ∂ν) = -v j.1 := by
      rw [integral_neg, hmean j]
    simpa only [hInt, zero_sub, neg_neg, add_zero, sub_neg_eq_add, add_comm, Z, c, sub_eq_add_neg] using h
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hHoeffding := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ
    (c := fun _ => c) (s := Finset.univ) (fun j _ => hSub j)
    (ε := (m : ℝ) * η) (by positivity)
  have hv : 0 ≤ ∑ i, v i :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hSet : {d | bernsteinBound K t (empirical Y d + η) < p} ⊆
      {d | (m : ℝ) * η ≤ ∑ j, Z j d} := by
    intro d hd
    change bernsteinBound K t (empirical Y d + η) < p at hd
    change (m : ℝ) * η ≤ ∑ j, Z j d
    have hless : empirical Y d + η < ∑ i, v i := by
      by_contra! hle
      exact (not_lt_of_ge (hbernstein.trans (bernsteinMono K t _ _ hK ht hv hle))) hd
    have hmul : (∑ j : Fin n × Fin m, (Y j d) ^ 2) < ((∑ i, v i) - η) * m := by
      have hdiv : (∑ j : Fin n × Fin m, (Y j d) ^ 2) / (m : ℝ) < (∑ i, v i) - η := by
        unfold empirical at hless
        linarith
      exact (div_lt_iff₀ hmR).mp hdiv
    have hsum : (∑ j : Fin n × Fin m, v j.1) = (m : ℝ) * ∑ i, v i := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      simp
    simp only [Z, Finset.sum_sub_distrib, hsum]
    linarith
  refine (measureReal_mono hSet (measure_ne_top ν _)).trans (hHoeffding.trans_eq ?_)
  congr 1
  have hc : (c : ℝ) = (K ^ 2 / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg K)]
  simp [Finset.sum_const, hc, Fintype.card_prod]
  ring

