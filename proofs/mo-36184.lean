import OMAStatements.S_mo_36184
import Mathlib

/-! Proof for mo-36184 (own construction): H is l2 of copies of C^3; A acts as diag(1,0,-1)
on every block and B as a 3x3 Hermitian block B_k with entries r_k, i t_k where 2 r_k^2 + t_k^2 = 1.
Every block of M = xA + yB satisfies M^3 = (x^2+y^2) M, which gives the spectrum, and AB has the
eigenvalue i t_k on block k, so AB is not algebraic and the generated algebra is infinite dimensional. -/


namespace OMA.P36184

open scoped InnerProductSpace Matrix

abbrev E := EuclideanSpace ℂ (Fin 3)
noncomputable abbrev H := lp (fun _ : ℕ => E) 2

theorem two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

theorem key_sum (T : ℕ → E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ k, ‖T k‖ ≤ C) (f : H)
    (s : Finset ℕ) :
    ∑ k ∈ s, ‖T k (f k)‖ ^ (2 : ENNReal).toReal ≤ (C * ‖f‖) ^ (2 : ENNReal).toReal := by
  rw [two_toReal]
  simp only [Real.rpow_two]
  calc ∑ k ∈ s, ‖T k (f k)‖ ^ 2 ≤ ∑ k ∈ s, C ^ 2 * ‖f k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ‖T k (f k)‖ ≤ C * ‖f k‖ :=
          ((T k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _))
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C ^ 2 * ∑ k ∈ s, ‖f k‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * ‖f‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := lp.sum_rpow_le_norm_rpow (p := 2) (by rw [two_toReal]; norm_num) f s
        simpa only [two_toReal, Real.rpow_two] using this
    _ = (C * ‖f‖) ^ 2 := by ring

noncomputable def blockOp (T : ℕ → E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ k, ‖T k‖ ≤ C) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun k => T k (f k),
        (memℓp_gen_iff'' (by rw [two_toReal]; norm_num)).2
          ⟨_, by positivity, key_sum T C hC hT f⟩⟩
      map_add' := fun f g => by ext1; funext k; exact map_add (T k) _ _
      map_smul' := fun c f => by ext1; funext k; simp [lp.coeFn_smul] }
    C (fun f => lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num)
      (mul_nonneg hC (norm_nonneg _)) (key_sum T C hC hT f))

theorem blockOp_apply (T : ℕ → E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ k, ‖T k‖ ≤ C) (f : H)
    (k : ℕ) : blockOp T C hC hT f k = T k (f k) := by
  unfold blockOp; rw [LinearMap.mkContinuous_apply]; rfl

theorem norm_le_one_of_cube {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) (h3 : X ^ 3 = X) :
    ‖X‖ ≤ 1 := by
  have h1 : ‖X‖ * ‖X‖ = ‖X ^ 2‖ := by
    rw [← CStarRing.norm_star_mul_self, hX.star_eq, sq]
  have h2 : ‖X ^ 2‖ * ‖X ^ 2‖ = ‖X ^ 2‖ := by
    rw [← CStarRing.norm_star_mul_self, (hX.pow 2).star_eq, ← pow_add,
      show 2 + 2 = 1 + 3 by rfl, pow_add, h3, pow_one, ← sq]
  have h4 : ‖X ^ 2‖ ≤ 1 := by
    rcases eq_or_ne ‖X ^ 2‖ 0 with h | h
    · rw [h]; norm_num
    · have := mul_right_cancel₀ h (h2.trans (one_mul _).symm); linarith
  nlinarith [norm_nonneg X]

theorem blockOp_isSelfAdjoint (T : ℕ → E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ k, ‖T k‖ ≤ C)
    (hs : ∀ k, IsSelfAdjoint (T k)) : IsSelfAdjoint (blockOp T C hC hT) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe, lp.inner_eq_tsum, blockOp_apply]
  congr 1; ext k
  exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 (hs k)) (f k) (g k)

open Complex in
noncomputable def A0 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]

open Complex in
noncomputable def Bm (R T : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, R, I * T; R, 0, R; -(I * T), R, 0]

theorem cube (x y R T : ℂ) (hrel : 2 * R ^ 2 + T ^ 2 = 1) :
    (x • A0 + y • Bm R T) ^ 3 = (x ^ 2 + y ^ 2) • (x • A0 + y • Bm R T) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, A0, Bm]
  · linear_combination (-x*y^2*T^2) * hI + (x*y^2) * hrel
  · linear_combination (-y^3*R*T^2) * hI + (y^3*R) * hrel
  · linear_combination (-y^3*T^3*Complex.I) * hI + (y^3*T*Complex.I) * hrel
  · linear_combination (-y^3*R*T^2) * hI + (y^3*R) * hrel
  · linear_combination (0:ℂ) * hI
  · linear_combination (-y^3*R*T^2) * hI + (y^3*R) * hrel
  · linear_combination (y^3*T^3*Complex.I) * hI + (-y^3*T*Complex.I) * hrel
  · linear_combination (-y^3*R*T^2) * hI + (y^3*R) * hrel
  · linear_combination (x*y^2*T^2) * hI + (-x*y^2) * hrel

theorem detf (x y z R T : ℂ) (hrel : 2 * R ^ 2 + T ^ 2 = 1) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (x • A0 + y • Bm R T)).det = z ^ 3 - z * (x ^ 2 + y ^ 2) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Matrix.det_fin_three]
  simp [A0, Bm, Matrix.one_apply]
  linear_combination (y^2*T^2*z) * hI + (-y^2*z) * hrel

theorem ABvec (R T : ℂ) : (A0 * Bm R T) *ᵥ ![1, 0, 1] = (Complex.I * T) • ![1, 0, 1] := by
  ext i; fin_cases i <;> simp [A0, Bm, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

noncomputable def uu (k : ℕ) : ℝ := (k : ℝ) + 1
noncomputable def rr (k : ℕ) : ℝ := 2 * uu k / (1 + 2 * uu k ^ 2)
noncomputable def tt (k : ℕ) : ℝ := (1 - 2 * uu k ^ 2) / (1 + 2 * uu k ^ 2)

theorem hrelR (k : ℕ) : 2 * (rr k : ℂ) ^ 2 + (tt k : ℂ) ^ 2 = 1 := by
  have h : 2 * rr k ^ 2 + tt k ^ 2 = 1 := by
    have : (0 : ℝ) < 1 + 2 * uu k ^ 2 := by positivity
    unfold rr tt; field_simp; ring
  exact_mod_cast h

theorem tt_inj : Function.Injective tt := by
  intro a b h
  have ha : (0 : ℝ) < 1 + 2 * uu a ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + 2 * uu b ^ 2 := by positivity
  unfold tt at h
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  have h2 : uu a ^ 2 = uu b ^ 2 := by nlinarith
  have h3 : uu a = uu b := by
    have : (0:ℝ) ≤ uu a := by unfold uu; positivity
    have : (0:ℝ) ≤ uu b := by unfold uu; positivity
    nlinarith [sq_nonneg (uu a - uu b), sq_nonneg (uu a + uu b)]
  unfold uu at h3; exact_mod_cast (by linarith : (a : ℝ) = b)

theorem Bm_herm (k : ℕ) : (Bm (rr k) (tt k))ᴴ = Bm (rr k) (tt k) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm, Matrix.conjTranspose_apply]

theorem A0_herm : A0ᴴ = A0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, Matrix.conjTranspose_apply]

theorem sa_of_herm {M : Matrix (Fin 3) (Fin 3) ℂ} (h : Mᴴ = M) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, h]

theorem A0_cube : A0 ^ 3 = A0 := by
  have := cube 1 0 0 1 (by norm_num); simpa using this

theorem Bm_cube (k : ℕ) : Bm (rr k) (tt k) ^ 3 = Bm (rr k) (tt k) := by
  have := cube 0 1 (rr k) (tt k) (hrelR k); simpa using this

theorem normA : ∀ _k : ℕ, ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A0‖ ≤ 1 := fun _ =>
  norm_le_one_of_cube (sa_of_herm A0_herm) (by rw [← map_pow, A0_cube])

theorem normB : ∀ k : ℕ, ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Bm (rr k) (tt k))‖ ≤ 1 :=
  fun k => norm_le_one_of_cube (sa_of_herm (Bm_herm k)) (by rw [← map_pow, Bm_cube])

noncomputable def Aop : H →L[ℂ] H :=
  blockOp (fun _ => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A0) 1 zero_le_one normA

noncomputable def Bop : H →L[ℂ] H :=
  blockOp (fun k => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Bm (rr k) (tt k))) 1 zero_le_one normB

noncomputable def Mk (x y : ℂ) (k : ℕ) : E →L[ℂ] E :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (x • A0 + y • Bm (rr k) (tt k))

theorem hM (x y : ℂ) (f : H) (k : ℕ) : (x • Aop + y • Bop) f k = Mk x y k (f k) := by
  change x • Aop f k + y • Bop f k = _
  rw [Aop, Bop, blockOp_apply, blockOp_apply, Mk, map_add, map_smul, map_smul]
  rfl

theorem hMpow (x y : ℂ) (n : ℕ) (f : H) (k : ℕ) :
    ((x • Aop + y • Bop) ^ n) f k = (Mk x y k ^ n) (f k) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, hM, ih, pow_succ', ContinuousLinearMap.mul_apply]

theorem Mcube (x y : ℂ) : (x • Aop + y • Bop) ^ 3 = (x ^ 2 + y ^ 2) • (x • Aop + y • Bop) := by
  ext1 f; ext1; funext k
  rw [hMpow, Mk, ← map_pow, cube x y _ _ (hrelR k), map_smul]
  change _ = (x ^ 2 + y ^ 2) • ((x • Aop + y • Bop) f k)
  rw [hM, Mk]
  rfl

noncomputable def e0 : E := WithLp.toLp 2 ![1, 0, 0]

theorem e0_ne : e0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [e0] at this

theorem H_nontriv : Nontrivial H :=
  ⟨⟨lp.single 2 0 e0, 0, fun h => e0_ne (by
    have := congrArg (fun v : H => v 0) h
    simpa [lp.single_apply_self] using this)⟩⟩

theorem spec_sub (x y z : ℂ) (hz : z ∈ spectrum ℂ (x • Aop + y • Bop)) :
    z * (z ^ 2 - x ^ 2 - y ^ 2) = 0 := by
  have := H_nontriv
  set M := x • Aop + y • Bop
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C (x ^ 2 + y ^ 2) * Polynomial.X
  have hp : Polynomial.aeval M p = 0 := by
    simp only [p, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [Mcube]; exact sub_self _
  have := spectrum.subset_polynomial_aeval M p ⟨z, hz, rfl⟩
  rw [hp, spectrum.zero_eq] at this
  have h0 : Polynomial.eval z p = 0 := this
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at h0
  linear_combination h0

theorem spec_sup (x y z : ℂ) (hz : z * (z ^ 2 - x ^ 2 - y ^ 2) = 0) :
    z ∈ spectrum ℂ (x • Aop + y • Bop) := by
  have hdet := detf x y z (rr 0) (tt 0) (hrelR 0)
  rw [show z ^ 3 - z * (x ^ 2 + y ^ 2) = 0 by linear_combination hz] at hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set wE : E := WithLp.toLp 2 w
  have hwE : wE ≠ 0 := by
    intro h; apply hw0; ext i
    have := congrArg (fun v : E => v i) h; simpa [wE] using this
  have hker : Mk x y 0 wE = z • wE := by
    have h1 : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (x • A0 + y • Bm (rr 0) (tt 0))) wE = 0 := by
      rw [Matrix.toEuclideanCLM_toLp, hw]; rfl
    rw [map_sub, map_smul, map_one, ContinuousLinearMap.sub_apply] at h1
    have h2 := sub_eq_zero.1 h1
    rw [Mk, ← h2, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  rw [spectrum.mem_iff]
  intro hu
  set v : H := lp.single 2 0 wE
  have hv : (algebraMap ℂ (H →L[ℂ] H) z - (x • Aop + y • Bop)) v = 0 := by
    ext1; funext k
    change z • v k - (x • Aop + y • Bop) v k = 0
    rw [hM]
    by_cases hk : k = 0
    · subst hk; simp only [v, lp.single_apply_self, hker, sub_self]
    · simp only [v, lp.single_apply_ne _ _ _ hk, map_zero, smul_zero, sub_self]
  have : v = 0 := by
    have := congrArg (fun u => ((hu.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) u) hv
    simp only [map_zero] at this
    rw [← this]
    change v = (((hu.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * hu.unit) v
    rw [Units.inv_mul]; rfl
  apply hwE
  have := congrArg (fun u : H => u 0) this
  simpa [v, lp.single_apply_self] using this

theorem aeval_eigen (T : H →L[ℂ] H) (v : H) (μ : ℂ) (hv : T v = μ • v) (p : Polynomial ℂ) :
    (Polynomial.aeval T p) v = p.eval μ • v := by
  have hpow : ∀ n : ℕ, (T ^ n) v = μ ^ n • v := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, ContinuousLinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ContinuousLinearMap.smul_apply, hpow, smul_smul]

noncomputable def e13 : E := WithLp.toLp 2 ![1, 0, 1]

theorem e13_ne : e13 ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [e13] at this

theorem AB_eigen (k : ℕ) : (Aop * Bop) (lp.single 2 k e13) =
    (Complex.I * (tt k : ℂ)) • lp.single 2 k e13 := by
  ext1; funext j
  change Aop (Bop (lp.single 2 k e13)) j = (Complex.I * (tt k : ℂ)) • ((lp.single 2 k e13 : H) j)
  simp only [Aop, Bop, blockOp_apply]
  by_cases hj : j = k
  · subst hj
    rw [lp.single_apply_self, ← ContinuousLinearMap.mul_apply, ← map_mul, e13,
      Matrix.toEuclideanCLM_toLp, ABvec]
    rfl
  · rw [lp.single_apply_ne _ _ _ hj]; simp

theorem not_fin : ¬ FiniteDimensional ℂ (Algebra.adjoin ℂ ({Aop, Bop} : Set (H →L[ℂ] H))) := by
  intro hfin
  set S := Algebra.adjoin ℂ ({Aop, Bop} : Set (H →L[ℂ] H))
  have hA : Aop ∈ S := Algebra.subset_adjoin (by simp)
  have hB : Bop ∈ S := Algebra.subset_adjoin (by simp)
  let AB : S := ⟨Aop * Bop, S.mul_mem hA hB⟩
  have hint : IsIntegral ℂ AB := Algebra.IsIntegral.isIntegral AB
  obtain ⟨p, hmon, hp⟩ := hint
  have hp' : Polynomial.aeval (Aop * Bop) p = 0 := by
    have := Polynomial.aeval_algHom_apply S.val AB p
    rw [← Polynomial.aeval_def] at hp
    rw [hp, map_zero] at this
    exact this
  have hroot : ∀ k, p.IsRoot (Complex.I * (tt k : ℂ)) := by
    intro k
    have := aeval_eigen _ _ _ (AB_eigen k) p
    rw [hp', ContinuousLinearMap.zero_apply] at this
    have h2 : (0 : E) = Polynomial.eval (Complex.I * (tt k : ℂ)) p • ((lp.single 2 k e13 : H) k) :=
      congrArg (fun u : H => u k) this
    rw [lp.single_apply_self] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_right e13_ne
  have hinf : Set.Infinite {z | p.IsRoot z} := by
    refine Set.Infinite.mono (fun z hz => ?_) (Set.infinite_range_of_injective
      (f := fun k => Complex.I * (tt k : ℂ)) ?_)
    · obtain ⟨k, rfl⟩ := hz; exact hroot k
    · intro a b h
      apply tt_inj
      have := mul_left_cancel₀ Complex.I_ne_zero h
      exact_mod_cast this
  exact hmon.ne_zero (Polynomial.eq_zero_of_infinite_isRoot p hinf)

end OMA.P36184

theorem OMA.P36184.mainP : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (A B : H →L[ℂ] H),
    IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
    (∀ x y z : ℂ, z ∈ spectrum ℂ (x • A + y • B) ↔ z * (z^2-x^2-y^2) = 0) ∧
    ¬ FiniteDimensional ℂ (Algebra.adjoin ℂ ({A,B} : Set (H →L[ℂ] H))) :=
  ⟨OMA.P36184.H, inferInstance, inferInstance, inferInstance, OMA.P36184.Aop, OMA.P36184.Bop,
    OMA.P36184.blockOp_isSelfAdjoint _ _ _ _ (fun _ => OMA.P36184.sa_of_herm OMA.P36184.A0_herm),
    OMA.P36184.blockOp_isSelfAdjoint _ _ _ _ (fun k => OMA.P36184.sa_of_herm (OMA.P36184.Bm_herm k)),
    fun x y z => ⟨OMA.P36184.spec_sub x y z, OMA.P36184.spec_sup x y z⟩, OMA.P36184.not_fin⟩

theorem OMA.solution : type_of% @OMA.S_mo_36184.main := OMA.P36184.mainP
