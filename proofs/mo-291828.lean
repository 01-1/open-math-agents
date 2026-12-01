import OMAStatements.S_mo_291828

open TensorProduct nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_291828.main := by
  classical
  intro A B _ _ _ _ _ _ _ hinj _ _ _
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Algebra.FormallyUnramified A B := ⟨inferInstance⟩
  let K := FractionRing A
  let L := FractionRing B
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : Module.Finite K L := Module.Finite.of_isLocalization A B A⁰
  -- the diagonal idempotent of the unramified algebra
  obtain ⟨t, ht₁, ht₂⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := A) (S := B)).mp inferInstance
  let ιa : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  have hιa : ∀ b, ιa b = algebraMap B L b := fun _ => rfl
  -- `G ψ (b ⊗ c) = ψ c * b`
  let G : (L →ₗ[A] L) → (B ⊗[A] B →ₗ[A] L) := fun ψ =>
    TensorProduct.lift (LinearMap.mk₂ A (fun b c => ψ (ιa c) * ιa b)
      (by intros; simp [mul_add]) (by intros; simp)
      (by intros; simp [add_mul]) (by intros; simp))
  have hG : ∀ ψ b c, G ψ (b ⊗ₜ[A] c) = ψ (ιa c) * ιa b := fun _ _ _ => rfl
  have hGsmul : ∀ (a : A) ψ τ, G (a • ψ) τ = a • G ψ τ := by
    intro a ψ τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [hG]
    | add τ₁ τ₂ h₁ h₂ => simp [h₁, h₂]
  have hA : ∀ ψ s τ, G ψ ((1 ⊗ₜ[A] s) * τ) = G (ψ ∘ₗ LinearMap.mulLeft A (ιa s)) τ := by
    intro ψ s τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [hG]
    | add τ₁ τ₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hB : ∀ ψ s τ, G ψ ((s ⊗ₜ[A] 1) * τ) = ιa s * G ψ τ := by
    intro ψ s τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [hG]; ring
    | add τ₁ τ₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hs : ∀ ψ s, G (ψ ∘ₗ LinearMap.mulLeft A (ιa s)) t = ιa s * G ψ t := by
    intro ψ s
    have h := ht₁ s
    rw [sub_mul, sub_eq_zero] at h
    rw [← hA, h, hB]
  have hu : ∀ ψ (u : L), G (ψ ∘ₗ LinearMap.mulLeft A u) t = u * G ψ t := by
    intro ψ u
    obtain ⟨⟨s, m⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B A⁰) u
    obtain ⟨a, ha, ham⟩ := m.2
    have ha0 : algebraMap A L a ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A B L]
      intro h0
      have h1 := (IsFractionRing.injective B L) (h0.trans (map_zero _).symm)
      have h2 := hinj (h1.trans (map_zero _).symm)
      exact (nonZeroDivisors.ne_zero ha) h2
    have hus : u * algebraMap A L a = ιa s := by
      rw [IsScalarTower.algebraMap_apply A B L, ham]; exact h
    have e1 : ψ ∘ₗ LinearMap.mulLeft A (ιa s) = a • (ψ ∘ₗ LinearMap.mulLeft A u) := by
      ext y
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply]
      rw [← hus, ← map_smul, Algebra.smul_def]
      congr 1; ring
    have e2 := hs ψ s
    rw [e1, hGsmul, ← hus, Algebra.smul_def] at e2
    have e3 : algebraMap A L a * G (ψ ∘ₗ LinearMap.mulLeft A u) t
        = algebraMap A L a * (u * G ψ t) := by rw [e2]; ring
    exact mul_left_cancel₀ ha0 e3
  -- a `K`-basis of `L` and its coordinate maps
  let e := Module.finBasis K L
  let ψc : Fin (Module.finrank K L) → (L →ₗ[A] L) := fun j =>
    (Algebra.linearMap K L).restrictScalars A ∘ₗ (e.coord j).restrictScalars A
  have hψc : ∀ j y, ψc j y = algebraMap K L (e.repr y j) := fun _ _ => rfl
  let θ : L → (L →ₗ[A] L) := fun x =>
    (Algebra.linearMap K L).restrictScalars A ∘ₗ (Algebra.trace K L).restrictScalars A ∘ₗ
      LinearMap.mulLeft A x
  have hθ : ∀ x y, θ x y = algebraMap K L (Algebra.trace K L (x * y)) := fun _ _ => rfl
  have hC : ∀ x τ, ∑ j, G (ψc j ∘ₗ LinearMap.mulLeft A (x * e j)) τ = G (θ x) τ := by
    intro x τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      simp only [hG, LinearMap.comp_apply, LinearMap.mulLeft_apply, hψc, hθ]
      rw [← Finset.sum_mul, ← map_sum, Algebra.trace_eq_matrix_trace e, Matrix.trace]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_right_comm]
    | add τ₁ τ₂ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
  have hD : ∀ x τ, ∑ j, (x * e j) * G (ψc j) τ = x * ιa (Algebra.TensorProduct.lmul' A τ) := by
    intro x τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      simp only [hG, hψc, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
      have hsum := e.sum_repr (ιa c)
      calc ∑ j, x * e j * (algebraMap K L (e.repr (ιa c) j) * ιa b)
          = x * ιa b * ∑ j, e.repr (ιa c) j • e j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.smul_def]; ring
        _ = x * (ιa b * ιa c) := by rw [hsum]; ring
    | add τ₁ τ₂ h₁ h₂ => simp [Finset.sum_add_distrib, mul_add, h₁, h₂]
  -- the trace formula `x = ∑ Tr(x cᵢ) bᵢ` for `t = ∑ bᵢ ⊗ cᵢ`
  have hmain : ∀ x : L, G (θ x) t = x := by
    intro x
    rw [← hC]
    simp only [hu]
    rw [hD, ht₂, map_one, mul_one]
  have hE : ∀ x : L, IsIntegral A x → ∀ τ, G (θ x) τ ∈ (algebraMap B L).range := by
    intro x hx τ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [hG, hθ]
      have hc : IsIntegral A (ιa c) := (Algebra.IsIntegral.isIntegral c).map ιa
      have htr : IsIntegral A (Algebra.trace K L (x * ιa c)) :=
        Algebra.isIntegral_trace (hx.mul hc)
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
      refine ⟨algebraMap A B a * b, ?_⟩
      have h3 : algebraMap B L (algebraMap A B a) = algebraMap K L (algebraMap A K a) := by
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact (by rw [map_mul, h3, ha] :
        algebraMap B L (algebraMap A B a * b)
          = algebraMap K L (Algebra.trace K L (x * ιa c)) * algebraMap B L b)
    | add τ₁ τ₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  rw [isIntegrallyClosed_iff L]
  intro x hx
  have hxA : IsIntegral A x := isIntegral_trans x hx
  obtain ⟨y, hy⟩ := hE x hxA t
  exact ⟨y, hy.trans (hmain x)⟩
