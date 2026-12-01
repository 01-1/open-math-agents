import OMAStatements.S_mo_80031

open scoped TensorProduct

namespace OMA.S_mo_80031

private lemma bijective_alpha_of_finite_free {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Free A M] [Module.Finite A M] :
    Function.Bijective (alpha A B M N) := by
  have heq : (alpha A B M N : ((M →ₗ[A] N) ⊗[A] B) → (M →ₗ[A] (N ⊗[A] B))) =
      rTensorHomEquivHomRTensor A M N B := by
    ext t m
    exact (rTensorHomEquivHomRTensor_apply t).symm ▸ rfl
  rw [heq]
  exact (rTensorHomEquivHomRTensor A M N B).bijective

private lemma exists_fin_sum_tmul {R : Type u} {M : Type u} {N : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (t : M ⊗[R] N) :
    ∃ (k : ℕ) (m : Fin k → M) (n : Fin k → N), t = ∑ j : Fin k, m j ⊗ₜ[R] n j := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨k₁, m₁, n₁, rfl⟩ := ihx
    obtain ⟨k₂, m₂, n₂, rfl⟩ := ihy
    refine ⟨k₁ + k₂, Fin.append m₁ m₂, Fin.append n₁ n₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

end OMA.S_mo_80031

theorem OMA.solution : type_of% @OMA.S_mo_80031.main := by
  intro A B _ _ _ hCok
  open OMA.S_mo_80031 in
  refine Module.Flat.of_forall_exists_factorization fun {l} {f} {x} hx ↦ ?_
  let φ : A →ₗ[A] (Fin l →₀ A) := LinearMap.toSpanSingleton A (Fin l →₀ A) f
  have h1 : Function.Bijective (alpha A B A A) := bijective_alpha_of_finite_free A A
  have h2 : Function.Bijective (alpha A B (Fin l →₀ A) A) :=
    bijective_alpha_of_finite_free (Fin l →₀ A) A
  have hQ : Function.Bijective (alpha A B ((Fin l →₀ A) ⧸ LinearMap.range φ) A) :=
    hCok A A (Fin l →₀ A) φ h1 h2
  let Q := (Fin l →₀ A) ⧸ LinearMap.range φ
  let xTensor : (Fin l →₀ A) →ₗ[A] (A ⊗[A] B) :=
    (TensorProduct.lid A B).symm.toLinearMap ∘ₗ x
  have hker : LinearMap.range φ ≤ LinearMap.ker xTensor := by
    rintro _ ⟨r, rfl⟩
    simp only [LinearMap.mem_ker, xTensor, LinearMap.comp_apply,
      φ, LinearMap.toSpanSingleton_apply, map_smul, hx, smul_zero, map_zero]
  let xBar : Q →ₗ[A] (A ⊗[A] B) := (LinearMap.range φ).liftQ xTensor hker
  obtain ⟨T, hT⟩ := hQ.2 xBar
  obtain ⟨k, h, b, rfl⟩ := exists_fin_sum_tmul T
  let a : (Fin l →₀ A) →ₗ[A] (Fin k →₀ A) :=
    ∑ j : Fin k, (Finsupp.lsingle j) ∘ₗ (h j) ∘ₗ (LinearMap.range φ).mkQ
  let y : (Fin k →₀ A) →ₗ[A] B := Finsupp.linearCombination A b
  refine ⟨k, a, y, ?_, ?_⟩
  · refine LinearMap.ext fun u ↦ ?_
    have hTu : alpha A B Q A (∑ j : Fin k, h j ⊗ₜ[A] b j) ((LinearMap.range φ).mkQ u) =
        xBar ((LinearMap.range φ).mkQ u) :=
      LinearMap.congr_fun hT ((LinearMap.range φ).mkQ u)
    have hlhs := congrArg (TensorProduct.lid A B) hTu
    have hrhs : (TensorProduct.lid A B) (xBar ((LinearMap.range φ).mkQ u)) = x u := by
      change (TensorProduct.lid A B) ((LinearMap.range φ).liftQ xTensor hker
        (Submodule.Quotient.mk u)) = x u
      rw [Submodule.liftQ_apply]
      simp [xTensor]
    rw [hrhs] at hlhs
    rw [← hlhs]
    simp only [map_sum, LinearMap.sum_apply, alpha,
      TensorProduct.rTensorHomToHomRTensor_apply, TensorProduct.lid_tmul,
      LinearMap.comp_apply, a, y, Finsupp.lsingle_apply, Finsupp.linearCombination_single]
  · have hf_mem : f ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
    have hmk : (LinearMap.range φ).mkQ f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf_mem
    simp [a, hmk]
