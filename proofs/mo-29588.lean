import OMAStatements.S_mo_29588

/-!
Disproof of mo-29588. Counterexample: `R1 = ℚ[[x]]`, `B = R2 = R1[[y]]`, `A = R3 = R2[[z]]`,
`f : A → B` the constant coefficient map (`z ↦ 0`), `M = B` (regular sequence `y, x`), and
`N` the maximal ideal of `A`. In `M ⊗_A N` the element `1 ⊗ z` is nonzero (a linear functional
to `ℚ` sends it to `1`) and is killed by the regular element `y` of `B`.
-/

namespace OMA.P_mo_29588

open PowerSeries IsLocalRing
open scoped TensorProduct Pointwise

abbrev R1 : Type := PowerSeries ℚ
abbrev R2 : Type := PowerSeries R1
abbrev R3 : Type := PowerSeries R2

noncomputable instance algA : Algebra R3 R2 := (PowerSeries.constantCoeff : R3 →+* R2).toAlgebra

theorem algMap_eq (a : R3) : algebraMap R3 R2 a = PowerSeries.constantCoeff a := rfl

theorem smul_eq (a : R3) (b : R2) : a • b = PowerSeries.constantCoeff a * b := rfl

instance locA : IsLocalHom (algebraMap R3 R2) :=
  ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩

/-- the augmentation of `R2`. -/
noncomputable def e2 : R2 →+* ℚ :=
  (PowerSeries.constantCoeff : R1 →+* ℚ).comp (PowerSeries.constantCoeff : R2 →+* R1)

/-- the augmentation of `R3`. -/
noncomputable def e3 : R3 →+* ℚ := e2.comp (PowerSeries.constantCoeff : R3 →+* R2)

/-- a copy of `ℚ`, used as an `R3`-module through the augmentation (a copy, so that no
`R3`-module structure is put on `ℚ` itself). -/
def K : Type := ℚ

noncomputable instance grpK : AddCommGroup K := inferInstanceAs (AddCommGroup ℚ)

noncomputable instance modK : Module R3 K := (Module.compHom ℚ e3 : Module R3 ℚ)

theorem mem_max2 (b : R2) : b ∈ maximalIdeal R2 ↔ e2 b = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  rfl

theorem mem_max3 (a : R3) : a ∈ maximalIdeal R3 ↔ e3 a = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]
  rfl

/-- the functional `b ⊗ p ↦ ε(b) ε(coefficient of z in p)` on the tensor product. -/
noncomputable def L : R2 ⊗[R3] (maximalIdeal R3) →ₗ[R3] K :=
  TensorProduct.lift (LinearMap.mk₂ R3
    (fun b p => (e2 b * e2 (PowerSeries.coeff 1 (p : R3)) : ℚ))
    (fun b b' p => by
      show (e2 (b + b') * e2 (PowerSeries.coeff 1 (p : R3)) : ℚ)
        = e2 b * e2 (PowerSeries.coeff 1 (p : R3)) + e2 b' * e2 (PowerSeries.coeff 1 (p : R3))
      simp [add_mul])
    (fun a b p => by
      show (e2 (PowerSeries.constantCoeff a * b) * e2 (PowerSeries.coeff 1 (p : R3)) : ℚ)
        = e3 a * (e2 b * e2 (PowerSeries.coeff 1 (p : R3)))
      simp [e3, mul_assoc])
    (fun b p q => by
      show (e2 b * e2 (PowerSeries.coeff 1 ((p : R3) + (q : R3))) : ℚ)
        = e2 b * e2 (PowerSeries.coeff 1 (p : R3)) + e2 b * e2 (PowerSeries.coeff 1 (q : R3))
      simp [mul_add])
    (fun a b p => by
      have hp : e2 (PowerSeries.constantCoeff (p : R3)) = 0 := (mem_max3 _).1 p.2
      show (e2 b * e2 (PowerSeries.coeff 1 (a * (p : R3))) : ℚ)
        = e3 a * (e2 b * e2 (PowerSeries.coeff 1 (p : R3)))
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [e3, hp]
      ring))

theorem L_tmul (b : R2) (p : maximalIdeal R3) :
    L (b ⊗ₜ[R3] p) = (e2 b * e2 (PowerSeries.coeff 1 (p : R3)) : ℚ) := rfl

theorem zmem : (PowerSeries.X : R3) ∈ maximalIdeal R3 := by
  rw [mem_max3]; simp [e3]

theorem cmem : (PowerSeries.C (PowerSeries.X : R2) : R3) ∈ maximalIdeal R3 := by
  rw [mem_max3]; simp [e3, e2]

theorem L_ne : L ((1 : R2) ⊗ₜ[R3] (⟨PowerSeries.X, zmem⟩ : maximalIdeal R3)) ≠ 0 := by
  rw [L_tmul]
  show ¬ ((e2 1 * e2 (PowerSeries.coeff 1 (PowerSeries.X : R3)) : ℚ) = 0)
  simp

theorem tors : (PowerSeries.X : R2) • ((1 : R2) ⊗ₜ[R3] (⟨PowerSeries.X, zmem⟩ : maximalIdeal R3))
    = 0 := by
  have h1 : (PowerSeries.X : R2) = (PowerSeries.C (PowerSeries.X : R2) : R3) • (1 : R2) := by
    simp [smul_eq]
  have h2 : (PowerSeries.C (PowerSeries.X : R2) : R3) • (⟨PowerSeries.X, zmem⟩ : maximalIdeal R3)
      = (PowerSeries.X : R3) • (⟨PowerSeries.C PowerSeries.X, cmem⟩ : maximalIdeal R3) := by
    apply Subtype.ext
    simp [mul_comm]
  have h3 : (PowerSeries.X : R3) • (1 : R2) = 0 := by simp [smul_eq]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, h1, TensorProduct.smul_tmul, h2,
    ← TensorProduct.smul_tmul, h3, TensorProduct.zero_tmul]

theorem depth : OMA.S_mo_29588.HasDepthGeTwo R3 R2 := by
  refine ⟨PowerSeries.C (PowerSeries.X : R2), PowerSeries.C (PowerSeries.C (PowerSeries.X : R1)),
    cmem, ?_, ?_⟩
  · rw [mem_max3]; simp [e3, e2]
  · have : Module.Finite R3 R2 :=
      Module.Finite.of_surjective (Algebra.linearMap R3 R2) (fun b => ⟨PowerSeries.C b, by
        show PowerSeries.constantCoeff (PowerSeries.C b : R3) = b
        simp⟩)
    refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R2 ?_ ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact cmem
      · rw [mem_max3]; simp [e3, e2]
    · rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R2 R2]
      have e : List.map (algebraMap R3 R2)
          [PowerSeries.C (PowerSeries.X : R2), PowerSeries.C (PowerSeries.C (PowerSeries.X : R1))]
          = [(PowerSeries.X : R2), PowerSeries.C (PowerSeries.X : R1)] := by
        simp [algMap_eq]
      rw [e, RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      refine ⟨(IsRegular.of_ne_zero PowerSeries.X_ne_zero).isSMulRegular, ?_⟩
      unfold QuotSMulTop
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
      intro x hx
      have key : ∀ y : R2, y ∈ (PowerSeries.X : R2) • (⊤ : Submodule R2 R2) ↔
          PowerSeries.constantCoeff y = 0 := by
        intro y
        rw [← PowerSeries.X_dvd_iff]
        constructor
        · rintro ⟨w, -, rfl⟩
          exact ⟨w, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨w, trivial, rfl⟩
      rw [key] at hx ⊢
      simpa [PowerSeries.X_ne_zero] using hx

end OMA.P_mo_29588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29588.main) := by
  intro h
  have tf := h OMA.P_mo_29588.R3 OMA.P_mo_29588.R2 OMA.P_mo_29588.R2
    (IsLocalRing.maximalIdeal OMA.P_mo_29588.R3) OMA.P_mo_29588.depth inferInstance
  have reg : IsRegular (PowerSeries.X : OMA.P_mo_29588.R2) :=
    IsRegular.of_ne_zero PowerSeries.X_ne_zero
  have inj := tf.isSMulRegular reg
  have z := inj (OMA.P_mo_29588.tors.trans (smul_zero _).symm)
  exact OMA.P_mo_29588.L_ne (by rw [z]; exact map_zero _)
