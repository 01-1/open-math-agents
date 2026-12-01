import OMAStatements.S_mo_450692

namespace OMA.P_mo_450692

open scoped Matrix.Norms.Operator
open NormedSpace OMA.S_mo_450692

lemma norm_entry_le_linfty (A : M) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 : ‖A i j‖ ≤ ‖Matrix.mulVec A (Pi.single j (1 : ℂ))‖ := by
    have hv : Matrix.mulVec A (Pi.single j (1 : ℂ)) i = A i j := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases j <;> simp
    simpa [hv] using norm_le_pi_norm (Matrix.mulVec A (Pi.single j (1 : ℂ))) i
  have h2 := Matrix.linfty_opNorm_mulVec A (Pi.single j (1 : ℂ))
  have h3 : ‖(Pi.single j (1 : ℂ) : Fin 2 → ℂ)‖ = 1 := by
    simp [Pi.norm_single]
  rw [h3, mul_one] at h2
  linarith

lemma hasDerivAt_exp_entry (A : M) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => exp (u • A) i j) ((exp (t • A) * A) i j) t := by
  have htend := hasDerivAt_iff_tendsto.mp (hasDerivAt_exp_smul_const A t)
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun u => ?_) (fun u => ?_)
  · positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiff :
        exp (u • A) i j - exp (t • A) i j - (u - t) • (exp (t • A) * A) i j =
          (exp (u • A) - exp (t • A) - (u - t) • (exp (t • A) * A)) i j := by
      simp
    rw [hdiff]
    exact norm_entry_le_linfty _ i j

lemma hasDerivAt_exp_entry' (A : M) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => exp (u • A) i j) ((A * exp (t • A)) i j) t := by
  have htend := hasDerivAt_iff_tendsto.mp (hasDerivAt_exp_smul_const' A t)
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun u => ?_) (fun u => ?_)
  · positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiff :
        exp (u • A) i j - exp (t • A) i j - (u - t) • (A * exp (t • A)) i j =
          (exp (u • A) - exp (t • A) - (u - t) • (A * exp (t • A))) i j := by
      simp
    rw [hdiff]
    exact norm_entry_le_linfty _ i j

lemma hasDerivAt_matrix_iff {f : ℝ → M} {f' : M} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j : Fin 2, HasDerivAt (fun u => f u i j) (f' i j) t := by
  let g : ℝ → Fin 2 → Fin 2 → ℂ := fun u => f u
  let g' : Fin 2 → Fin 2 → ℂ := f'
  have h1 : HasDerivAt f f' t ↔ HasDerivAt g g' t := Iff.rfl
  rw [h1, hasDerivAt_pi]
  exact forall_congr' fun _ => hasDerivAt_pi

lemma hasDerivAt_exp_smul_pi (A : M) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A)) (exp (t • A) * A) t :=
  hasDerivAt_matrix_iff.mpr fun i j => hasDerivAt_exp_entry A t i j

lemma det_exp_eq_one_of_trace_zero {A : M} (hA : A.trace = 0) : (exp A).det = 1 := by
  let g : ℝ → ℂ := fun t => (exp (t • A)).det
  have htr : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hA
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have he (i j : Fin 2) := hasDerivAt_exp_entry A t i j
    have hg_eq : g = fun u =>
        exp (u • A) 0 0 * exp (u • A) 1 1 - exp (u • A) 0 1 * exp (u • A) 1 0 := by
      ext u
      exact Matrix.det_fin_two (exp (u • A))
    rw [hg_eq]
    refine (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (exp (t • A) 0 0 * A 0 0 + exp (t • A) 0 1 * A 1 0) * exp (t • A) 1 1 +
          exp (t • A) 0 0 * (exp (t • A) 1 0 * A 0 1 + exp (t • A) 1 1 * A 1 1) -
          ((exp (t • A) 0 0 * A 0 1 + exp (t • A) 0 1 * A 1 1) * exp (t • A) 1 0 +
            exp (t • A) 0 1 * (exp (t • A) 1 0 * A 0 0 + exp (t • A) 1 1 * A 1 0))
          = (exp (t • A) 0 0 * exp (t • A) 1 1 - exp (t • A) 0 1 * exp (t • A) 1 0) *
              (A 0 0 + A 1 1) := by ring
      _ = 0 := by rw [htr, mul_zero]
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) 1 0
  dsimp only [g] at hconst
  simpa [one_smul, zero_smul, exp_zero, Matrix.det_one] using hconst

lemma exp_smul_add (z : M) (s t : ℝ) : exp ((s + t) • z) = exp (s • z) * exp (t • z) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl z).smul_left s |>.smul_right t)

lemma exp_smul_neg_mul (z : M) (t : ℝ) : exp ((-t) • z) * exp (t • z) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, exp_zero]

lemma exp_mul_exp_neg_smul (z : M) (t : ℝ) : exp (t • z) * exp ((-t) • z) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, exp_zero]

lemma hasDerivAt_matrix_mul {a b : ℝ → M} {a' b' : M} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun u => a u * b u) (a' * b t + a t * b') t := by
  rw [hasDerivAt_matrix_iff] at ha hb ⊢
  intro i j
  have hfun : (fun u => (a u * b u) i j) = fun u => a u i 0 * b u 0 j + a u i 1 * b u 1 j := by
    ext u; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  refine (((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma c_eq_exp_smul {c : ℝ → M} {z : M} (hc0 : c 0 = 1) (hadd : ∀ s t, c (s + t) = c s * c t)
    (hderiv0 : HasDerivAt c z 0) (t : ℝ) : c t = exp (t • z) := by
  have hderiv : ∀ s : ℝ, HasDerivAt c (c s * z) s := by
    intro s
    have h0_entry := hasDerivAt_matrix_iff.mp hderiv0
    have hs_entry (i j : Fin 2) :
        HasDerivAt (fun u => (c s * c u) i j) ((c s * z) i j) 0 := by
      have hfun : (fun u => (c s * c u) i j) = fun u => c s i 0 * c u 0 j + c s i 1 * c u 1 j := by
        ext u; rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfun]
      refine (((h0_entry 0 j).const_mul (c s i 0)).add
        ((h0_entry 1 j).const_mul (c s i 1))).congr_deriv ?_
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hs_prod : HasDerivAt (fun u => c (s + u)) (c s * z) 0 := by
      have h' : HasDerivAt (fun u => c s * c u) (c s * z) 0 :=
        hasDerivAt_matrix_iff.mpr hs_entry
      rwa [show (fun u => c s * c u) = (fun u => c (s + u)) from
        funext fun u => (hadd s u).symm] at h'
    have hcomp : HasDerivAt (fun u => c (s + (u - s))) ((1 : ℝ) • (c s * z)) s := by
      have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
      have h0' : HasDerivAt (fun u => c (s + u)) (c s * z) (s - s) := by
        simpa [sub_self] using hs_prod
      exact HasDerivAt.scomp s (g₁ := fun u => c (s + u)) (h := fun u : ℝ => u - s) h0' hsub
    simpa [add_sub_cancel, one_smul] using hcomp
  let f : ℝ → M := fun u => c u * exp ((-u) • z)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hneg : HasDerivAt (fun s : ℝ => exp ((-s) • z)) ((-z) * exp ((-u) • z)) u := by
      rw [hasDerivAt_matrix_iff]
      intro i j
      have h' := hasDerivAt_exp_entry' (-z) u i j
      simpa [smul_neg, neg_smul, Matrix.neg_mul] using h'
    convert hasDerivAt_matrix_mul (hderiv u) hneg using 1
    simp [mul_assoc]
  have hconst_entry (i j : Fin 2) : f t i j = f 0 i j := by
    have hdf : ∀ u : ℝ, HasDerivAt (fun s => f s i j) 0 u := fun u =>
      hasDerivAt_matrix_iff.mp (hf_deriv u) i j
    exact is_const_of_deriv_eq_zero
      (fun u => (hdf u).differentiableAt) (fun u => (hdf u).deriv) t 0
  have hft : f t = 1 := by
    ext i j
    rw [hconst_entry i j]
    simp [f, hc0]
  calc
    c t = c t * (exp ((-t) • z) * exp (t • z)) := by rw [exp_smul_neg_mul, mul_one]
    _ = f t * exp (t • z) := by simp [f, mul_assoc]
    _ = exp (t • z) := by rw [hft, one_mul]

end OMA.P_mo_450692

open scoped Matrix.Norms.Operator in
open NormedSpace OMA.S_mo_450692 OMA.P_mo_450692 in
theorem OMA.solution : type_of% @OMA.S_mo_450692.main := by
  intro x y hx hy
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb0, _, hby, hadd, hb1⟩
    let c : ℝ → M := fun t => b t * E x t
    have hc0 : c 0 = 1 := by simp [c, hb0, E]
    have hcadd : ∀ s t, c (s + t) = c s * c t := by
      intro s t
      dsimp only [c, E]
      rw [hadd s t, exp_smul_add x s t]
      calc
        b s * exp (s • x) * b t * exp ((-s) • x) * (exp (s • x) * exp (t • x))
            = b s * exp (s • x) * b t * (exp ((-s) • x) * exp (s • x)) * exp (t • x) := by
              simp only [mul_assoc]
        _ = b s * exp (s • x) * (b t * exp (t • x)) := by
              rw [exp_smul_neg_mul]; simp only [mul_one, mul_assoc]
    have hcderiv : HasDerivAt c (x + y) 0 := by
      have hex : HasDerivAt (E x) x 0 := by
        change HasDerivAt (fun u : ℝ => exp (u • x)) x 0
        simpa [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_pi x (0 : ℝ)
      convert hasDerivAt_matrix_mul hby hex using 1
      simp only [hb0, E, zero_smul, exp_zero, mul_one, one_mul]
      abel
    have hc1 : c 1 = exp (x + y) := by
      simpa using c_eq_exp_smul hc0 hcadd hcderiv 1
    have hb1_eq : b 1 = exp (x + y) * exp (-x) := by
      calc
        b 1 = c 1 * exp ((-1 : ℝ) • x) := by
              simp only [c, E, mul_assoc, one_smul]
              rw [show exp x * exp ((-1 : ℝ) • x) = exp ((1 : ℝ) • x) * exp ((-1 : ℝ) • x) by
                  simp,
                exp_mul_exp_neg_smul, mul_one]
        _ = exp (x + y) * exp (-x) := by rw [hc1, neg_one_smul]
    rw [← hb1, hb1_eq]
  · rintro rfl
    refine ⟨fun t => exp (t • (x + y)) * exp ((-t) • x), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro t
      rw [Matrix.det_mul]
      have ht1 : (t • (x + y)).trace = 0 := by
        simp [Matrix.trace_smul, Matrix.trace_add, hx, hy]
      have ht2 : ((-t) • x).trace = 0 := by
        simp [Matrix.trace_smul, hx]
      rw [det_exp_eq_one_of_trace_zero ht1, det_exp_eq_one_of_trace_zero ht2, mul_one]
    · have h1 : HasDerivAt (fun t : ℝ => exp (t • (x + y))) (x + y) 0 := by
        simpa [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_pi (x + y) (0 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => exp ((-t) • x)) (-x) 0 := by
        have h2' := hasDerivAt_exp_smul_pi (-x) (0 : ℝ)
        simpa [smul_neg, neg_smul, zero_smul, exp_zero, one_mul] using h2'
      convert hasDerivAt_matrix_mul h1 h2 using 1
      simp only [zero_smul, neg_zero, exp_zero, mul_one, one_mul]
      abel
    · intro s t
      dsimp only [E]
      rw [exp_smul_add (x + y) s t]
      have hmul : exp ((-(s + t)) • x) = exp ((-t) • x) * exp ((-s) • x) := by
        rw [show -(s + t) = -t + -s by ring, exp_smul_add x (-t) (-s)]
      rw [hmul]
      calc
        exp (s • (x + y)) * exp (t • (x + y)) * (exp ((-t) • x) * exp ((-s) • x))
            = exp (s • (x + y)) * 1 * (exp (t • (x + y)) * exp ((-t) • x)) * exp ((-s) • x) := by
              simp only [mul_one, mul_assoc]
        _ = exp (s • (x + y)) * (exp ((-s) • x) * exp (s • x)) *
              (exp (t • (x + y)) * exp ((-t) • x)) * exp ((-s) • x) := by
              rw [exp_smul_neg_mul]
        _ = exp (s • (x + y)) * exp ((-s) • x) * exp (s • x) *
              (exp (t • (x + y)) * exp ((-t) • x)) * exp ((-s) • x) := by
              simp only [mul_assoc]
    · simp [one_smul]
