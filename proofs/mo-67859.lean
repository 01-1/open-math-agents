import OMAStatements.S_mo_67859

open OMA.S_mo_67859 MeasureTheory Filter ProbabilityTheory Matrix
open scoped NNReal Topology

namespace OMA.P_mo_67859

private def L (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0

private def M (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j ∨ j = 0 then 1 else 0

private def C (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  L k * (L k)ᵀ

private lemma L_mul_M (k : ℕ) : L k * M k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [L, M, eq_comm]
    · intro m _ hm0
      simp [L, hm0, Ne.symm hm0]
    · simp
  · have hsum : ∑ m : Fin (k + 1), L k i m * M k m j =
        ∑ m ∈ ({i, (0 : Fin (k + 1))} : Finset (Fin (k + 1))), L k i m * M k m j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [L, Ne.symm hm.1, hm.2]
    rw [hsum, Finset.sum_pair hi]
    simp only [L, M, Matrix.of_apply, ↓reduceIte, hi, one_mul, neg_one_mul]
    by_cases hj : j = 0
    · subst hj
      simp [hi]
    · by_cases hij : i = j <;> simp [hij, hj, Ne.symm hj]

private lemma M_mul_L (k : ℕ) : M k * L k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [M, L]
      · intro m _ hm0
        simp [M, hm0, Ne.symm hm0]
      · simp
    · have hsum : ∑ m : Fin (k + 1), M k i m * L k m 0 =
          ∑ m ∈ ({i, (0 : Fin (k + 1))} : Finset (Fin (k + 1))), M k i m * L k m 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [M, Ne.symm hm.1, hm.2]
      rw [hsum, Finset.sum_pair hi]
      simp [M, L, hi]
  · rw [Finset.sum_eq_single j]
    · simp [M, L, hj]
    · intro m _ hmj
      simp [L, hmj, hj]
    · simp

private lemma C_inv (k : ℕ) : (C k)⁻¹ = (M k)ᵀ * M k := by
  apply Matrix.inv_eq_right_inv
  calc C k * ((M k)ᵀ * M k)
      = L k * ((L k)ᵀ * (M k)ᵀ) * M k := by simp [C, Matrix.mul_assoc]
    _ = L k * (M k * L k)ᵀ * M k := by rw [← Matrix.transpose_mul]
    _ = L k * M k := by rw [M_mul_L, Matrix.transpose_one, Matrix.mul_one]
    _ = 1 := L_mul_M k

private lemma C_posDef (k : ℕ) : (C k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simp [C, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul]
  · intro x hx
    have hLx : (L k)ᵀ.mulVec x ≠ 0 := by
      intro h0
      apply hx
      have h1 : ((M k)ᵀ * (L k)ᵀ).mulVec x = x := by
        rw [← Matrix.transpose_mul, L_mul_M, Matrix.transpose_one, Matrix.one_mulVec]
      rw [← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ (C k).mulVec x = ∑ i : Fin (k + 1), ((L k)ᵀ.mulVec x i) ^ 2 := by
      calc star x ⬝ᵥ (C k).mulVec x
          = x ⬝ᵥ (L k).mulVec ((L k)ᵀ.mulVec x) := by
              simp [C, Matrix.mulVec_mulVec]
        _ = ((L k)ᵀ.mulVec x) ⬝ᵥ ((L k)ᵀ.mulVec x) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ i : Fin (k + 1), ((L k)ᵀ.mulVec x i) ^ 2 := by
              simp [dotProduct, sq]
    rw [hdot]
    obtain ⟨i, hi⟩ : ∃ i, (L k)ᵀ.mulVec x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hLx (funext h)
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma C_nested (k : ℕ) (i j : Fin (k + 1)) :
    C (k + 1) i.castSucc j.castSucc = C k i j := by
  rw [C, C, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hlast : L (k + 1) i.castSucc (Fin.last (k + 1)) = 0 := by
    simp [L, Fin.castSucc_ne_last, hlast0]
  rw [Matrix.transpose_apply, hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm0 : (m.castSucc = (0 : Fin (k + 2))) ↔ (m = (0 : Fin (k + 1))) := by
    rw [Fin.ext_iff, Fin.ext_iff]; simp
  simp only [L, Matrix.of_apply, Matrix.transpose_apply, Fin.castSucc_inj, hm0]

private def embed (t : ℝ) : ℕ → ℝ := fun i ↦ if i = 0 then t else 0

private lemma measurable_embed : Measurable embed := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [embed, ↓reduceIte]
    exact measurable_id
  · simp [embed, hi, measurable_const]

private lemma theta_embed (n : ℕ) (t : ℝ) :
    theta C 0 n (embed t) = ((n : ℝ) + 1) * t := by
  simp only [theta, C_inv, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [embed, Fin.val_zero, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
    have hM0 : ∀ m : Fin (n + 1), M n m 0 = 1 := fun m ↦ by simp [M]
    simp [hM0]
  · intro j _ hj0
    have hj : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [embed, hj]
  · simp

private noncomputable def testFn : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ (1 + y ^ 2)⁻¹, by fun_prop (disch := intro y; positivity)⟩ 2 (by
      intro x y
      rw [Real.dist_eq]
      change |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ 2
      have hx0 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
      have hy0 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      have hx1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hy1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      rw [abs_le]
      constructor <;> linarith)

private lemma testFn_tendsto_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ ↦ testFn (((n : ℝ) + 1) * t)) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ (1 + (((n : ℝ) + 1) * t) ^ 2)⁻¹) atTop (𝓝 0)
  apply Tendsto.inv_tendsto_atTop
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const ht2)
  have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hmul : (n : ℝ) * t ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_right hn (le_of_lt ht2)
  nlinarith

end OMA.P_mo_67859

open OMA.P_mo_67859 in
theorem OMA.solution : type_of% @OMA.S_mo_67859.main := by
  refine ⟨(gaussianReal 0 1).map embed, ?_, ?_, C, C_posDef, C_nested, 0, ?_⟩
  · exact Measure.isProbabilityMeasure_map measurable_embed.aemeasurable
  · intro k v
    refine ⟨⟨(v 0) ^ 2, sq_nonneg _⟩, ?_⟩
    have hmeas : Measurable (fun x : ℕ → ℝ ↦ ∑ j : Fin (k + 1), v j * x j.val) := by
      fun_prop
    rw [Measure.map_map hmeas measurable_embed]
    have hcomp : (fun x : ℕ → ℝ ↦ ∑ j : Fin (k + 1), v j * x j.val) ∘ embed =
        fun t ↦ v 0 * t := by
      ext t
      simp only [Function.comp_apply]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [embed]
      · intro j _ hj0
        have hj : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [embed, hj]
      · simp
    rw [hcomp, gaussianReal_map_const_mul]
    simp
    rfl
  · rintro ⟨ν, hν, hlim⟩
    have hlim_f := hlim testFn
    have heq : ∀ n : ℕ,
        ∫ x, testFn (theta C 0 n x) ∂((gaussianReal 0 1).map embed) =
          ∫ t, testFn (((n : ℝ) + 1) * t) ∂(gaussianReal 0 1) := by
      intro n
      have hmeas_th : Measurable (fun x : ℕ → ℝ ↦ testFn (theta C 0 n x)) := by
        refine testFn.continuous.measurable.comp ?_
        unfold theta
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      rw [integral_map measurable_embed.aemeasurable hmeas_th.aestronglyMeasurable]
      simp_rw [theta_embed]
    simp_rw [heq] at hlim_f
    have hzero : Tendsto (fun n : ℕ ↦ ∫ t, testFn (((n : ℝ) + 1) * t) ∂(gaussianReal 0 1))
        atTop (𝓝 0) := by
      have hae_ne : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ 0 := by
        rw [ae_iff]
        have hset : {t : ℝ | ¬ t ≠ 0} = ({0} : Set ℝ) := by ext t; simp
        rw [hset, gaussianReal_of_var_ne_zero 0 one_ne_zero]
        exact withDensity_absolutelyContinuous _ _ (by simp)
      have hdom := tendsto_integral_of_dominated_convergence
        (μ := gaussianReal 0 1) (F := fun n t ↦ testFn (((n : ℝ) + 1) * t))
        (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
        (fun n ↦ (testFn.continuous.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun t ↦ by
          change ‖(1 + (((n : ℝ) + 1) * t) ^ 2)⁻¹‖ ≤ 1
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by nlinarith))
        (hae_ne.mono fun t ht ↦ testFn_tendsto_zero ht)
      simpa using hdom
    have hint0 : ∫ y, testFn y ∂ν = 0 := tendsto_nhds_unique hlim_f hzero
    have hint_ae : (testFn : ℝ → ℝ) =ᵐ[ν] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae]
      · exact hint0
      · exact ae_of_all _ fun y ↦ show 0 ≤ (1 + y ^ 2)⁻¹ by positivity
      · exact testFn.integrable ν
    have hpos : ∀ y : ℝ, (testFn : ℝ → ℝ) y ≠ 0 := fun y ↦
      inv_ne_zero (by positivity)
    have huniv : ν Set.univ = 0 := by
      have hsub : Set.univ ⊆ {y : ℝ | ¬ (testFn : ℝ → ℝ) y = 0} := fun y _ ↦ hpos y
      exact measure_mono_null hsub (ae_iff.mp hint_ae)
    have h1 : ν Set.univ = 1 := measure_univ
    rw [huniv] at h1
    exact zero_ne_one h1
