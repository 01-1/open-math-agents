import OMAStatements.S_mo_325927

namespace OMA.S_mo_325927.Proof

open OMA.S_mo_325927 AlgebraicGeometry TensorProduct

private lemma exists_denom_mul_mem {d : ℕ} (M : Submonoid (Lat d))
    (hM : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    ∃ m : M, ∀ g : Lat d, ∃ k : ℕ, g * (m : Lat d) ^ k ∈ M := by
  let S : Subgroup (Lat d) :=
    { carrier := {x | ∃ u v : Lat d, u ∈ M ∧ v ∈ M ∧ x = u * v⁻¹}
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, hu₁, hv₁, rfl⟩ ⟨u₂, v₂, hu₂, hv₂, rfl⟩
        exact ⟨u₁ * u₂, v₁ * v₂, M.mul_mem hu₁ hu₂, M.mul_mem hv₁ hv₂, by rw [mul_inv_rev]; ac_rfl⟩
      one_mem' := ⟨1, 1, M.one_mem, M.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨u, v, hu, hv, rfl⟩
        exact ⟨v, u, hv, hu, by group⟩ }
  have hS : Subgroup.closure (M : Set (Lat d)) ≤ S := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨x, 1, hx, M.one_mem, by simp⟩
  have htop : ∀ g : Lat d, g ∈ S := by
    intro g
    apply hS
    rw [hM]
    trivial
  let e : Fin d → Lat d := fun i => Multiplicative.ofAdd (Pi.single i (1 : ℤ))
  have he : ∀ i : Fin d, ∃ u v : Lat d, u ∈ M ∧ v ∈ M ∧ e i = u * v⁻¹ := fun i => htop (e i)
  have he_inv : ∀ i : Fin d, ∃ u v : Lat d, u ∈ M ∧ v ∈ M ∧ (e i)⁻¹ = u * v⁻¹ :=
    fun i => htop (e i)⁻¹
  choose u v hu hv huv using he
  choose u' v' hu' hv' huv' using he_inv
  let m : M := (∏ i : Fin d, (⟨v i, hv i⟩ : M)) * (∏ i : Fin d, (⟨v' i, hv' i⟩ : M))
  refine ⟨m, ?_⟩
  let H : Submonoid (Lat d) :=
    { carrier := {g | ∃ k : ℕ, g * (m : Lat d) ^ k ∈ M}
      mul_mem' := by
        rintro g₁ g₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        have eq1 : g₁ * g₂ * (m : Lat d) ^ (k₁ + k₂) =
            (g₁ * (m : Lat d) ^ k₁) * (g₂ * (m : Lat d) ^ k₂) := by
          rw [pow_add]
          ac_rfl
        rw [eq1]
        exact M.mul_mem hk₁ hk₂
      one_mem' := ⟨0, by simp⟩ }
  have hm_val : (m : Lat d) = (∏ i : Fin d, v i) * (∏ i : Fin d, v' i) := by
    simp [m]
  have heH : ∀ i : Fin d, e i ∈ H := by
    intro i
    refine ⟨1, ?_⟩
    rw [pow_one, hm_val, huv i]
    have hprod : ∏ j : Fin d, v j = v i * ∏ j ∈ Finset.univ.erase i, v j :=
      (Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)).symm
    rw [hprod]
    have hcalc : u i * (v i)⁻¹ * (v i * (∏ j ∈ Finset.univ.erase i, v j) * ∏ j : Fin d, v' j) =
        u i * (∏ j ∈ Finset.univ.erase i, v j) * ∏ j : Fin d, v' j := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hcalc]
    exact M.mul_mem (M.mul_mem (hu i) (M.prod_mem fun j _ => hv j)) (M.prod_mem fun j _ => hv' j)
  have he_invH : ∀ i : Fin d, (e i)⁻¹ ∈ H := by
    intro i
    refine ⟨1, ?_⟩
    rw [pow_one, hm_val, huv' i]
    have hprod : ∏ j : Fin d, v' j = v' i * ∏ j ∈ Finset.univ.erase i, v' j :=
      (Finset.mul_prod_erase Finset.univ v' (Finset.mem_univ i)).symm
    rw [hprod]
    have hcalc : u' i * (v' i)⁻¹ * ((∏ j : Fin d, v j) * (v' i * ∏ j ∈ Finset.univ.erase i, v' j)) =
        u' i * (∏ j : Fin d, v j) * ∏ j ∈ Finset.univ.erase i, v' j := by
      calc u' i * (v' i)⁻¹ * ((∏ j : Fin d, v j) * (v' i * ∏ j ∈ Finset.univ.erase i, v' j))
          = u' i * (∏ j : Fin d, v j) * ((v' i)⁻¹ * v' i) * ∏ j ∈ Finset.univ.erase i, v' j := by
            ac_rfl
        _ = u' i * (∏ j : Fin d, v j) * ∏ j ∈ Finset.univ.erase i, v' j := by
            simp
    rw [hcalc]
    exact M.mul_mem (M.mul_mem (hu' i) (M.prod_mem fun j _ => hv j)) (M.prod_mem fun j _ => hv' j)
  intro g
  have hg : g = ∏ i : Fin d,
      if 0 ≤ Multiplicative.toAdd g i then e i ^ (Multiplicative.toAdd g i).toNat
      else (e i)⁻¹ ^ (-Multiplicative.toAdd g i).toNat := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases h : 0 ≤ Multiplicative.toAdd g j
      · rw [if_pos h, toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
        simp [e, Int.toNat_of_nonneg h]
      · rw [if_neg h, toAdd_pow, toAdd_inv, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul]
        simp only [e, toAdd_ofAdd, Pi.single_apply, ↓reduceIte, mul_neg, mul_one]
        omega
    · intro i _ hij
      by_cases h : 0 ≤ Multiplicative.toAdd g i
      · rw [if_pos h, toAdd_pow]
        simp [e, Pi.smul_apply, hij]
      · rw [if_neg h, toAdd_pow, toAdd_inv]
        simp [e, Pi.smul_apply, hij]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  rw [hg]
  refine H.prod_mem fun i _ => ?_
  split_ifs
  · exact H.pow_mem (heH i) _
  · exact H.pow_mem (he_invH i) _

private lemma surj_incl {d : ℕ} (M : Submonoid (Lat d)) (m : M)
    (hm : ∀ g : Lat d, ∃ k : ℕ, g * (m : Lat d) ^ k ∈ M)
    (z : MonoidAlgebra ℂ (Lat d)) :
    ∃ (r : MonoidAlgebra ℂ M) (k : ℕ),
      z * incl M (MonoidAlgebra.of ℂ M m ^ k) = incl M r := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨r₁, k₁, h₁⟩ := ih₁
    obtain ⟨r₂, k₂, h₂⟩ := ih₂
    refine ⟨r₁ * MonoidAlgebra.of ℂ M m ^ k₂ + r₂ * MonoidAlgebra.of ℂ M m ^ k₁, k₁ + k₂, ?_⟩
    calc (z₁ + z₂) * incl M (MonoidAlgebra.of ℂ M m ^ (k₁ + k₂))
        = (z₁ * incl M (MonoidAlgebra.of ℂ M m ^ k₁)) * incl M (MonoidAlgebra.of ℂ M m ^ k₂) +
          (z₂ * incl M (MonoidAlgebra.of ℂ M m ^ k₂)) * incl M (MonoidAlgebra.of ℂ M m ^ k₁) := by
          rw [pow_add, map_mul]
          ring
      _ = incl M (r₁ * MonoidAlgebra.of ℂ M m ^ k₂ + r₂ * MonoidAlgebra.of ℂ M m ^ k₁) := by
          rw [h₁, h₂, map_add, map_mul, map_mul]
  | single g c =>
    obtain ⟨k, hk⟩ := hm g
    let m' : M := ⟨g * (m : Lat d) ^ k, hk⟩
    refine ⟨MonoidAlgebra.single m' c, k, ?_⟩
    rw [map_pow, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, mul_one, incl, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single]
    rfl

private noncomputable def actionMap {d : ℕ} (M : Submonoid (Lat d)) :
    MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M :=
  MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M) M
    { toFun := fun m => MonoidAlgebra.of ℂ (Lat d) (m : Lat d) ⊗ₜ[ℂ] MonoidAlgebra.of ℂ M m
      map_one' := by rw [Submonoid.coe_one, map_one, map_one]; rfl
      map_mul' := fun a b => by
        rw [Submonoid.coe_mul, map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul] }

private lemma actionMap_single {d : ℕ} (M : Submonoid (Lat d)) (m : M) :
    actionMap M (MonoidAlgebra.single m (1 : ℂ)) =
      MonoidAlgebra.of ℂ (Lat d) (m : Lat d) ⊗ₜ[ℂ] MonoidAlgebra.of ℂ M m := by
  rw [← MonoidAlgebra.of_apply]
  exact MonoidAlgebra.lift_of _ m

private lemma openImmersion_of_closure {d : ℕ} (M : Submonoid (Lat d))
    (hM : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (incl M).toRingHom)) := by
  obtain ⟨m, hm⟩ := exists_denom_mul_mem M hM
  let f : MonoidAlgebra ℂ M := MonoidAlgebra.of ℂ M m
  let _ : Algebra (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) :=
    (incl M).toRingHom.toAlgebra
  have hloc : IsLocalization.Away f (MonoidAlgebra ℂ (Lat d)) := by
    unfold IsLocalization.Away
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      have hunit : IsUnit (algebraMap (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) f) := by
        refine ⟨⟨MonoidAlgebra.of ℂ (Lat d) (m : Lat d),
          MonoidAlgebra.of ℂ (Lat d) (m : Lat d)⁻¹, ?_, ?_⟩, ?_⟩
        · rw [← map_mul, mul_inv_cancel, map_one]
        · rw [← map_mul, inv_mul_cancel, map_one]
        · simp [f, incl, RingHom.algebraMap_toAlgebra, MonoidAlgebra.of_apply]
      simpa [map_pow] using hunit.pow k
    · intro z
      obtain ⟨r, k, hr⟩ := surj_incl M m hm z
      exact ⟨⟨r, ⟨f ^ k, k, rfl⟩⟩, hr⟩
    · intro x y hxy
      have hinj : Function.Injective (incl M).toRingHom :=
        MonoidAlgebra.mapDomain_injective M.subtype_injective
      exact ⟨1, by simp [hinj hxy]⟩
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization f

end OMA.S_mo_325927.Proof

theorem OMA.solution : type_of% @OMA.S_mo_325927.main := by
  intro d M hM
  refine ⟨OMA.S_mo_325927.Proof.openImmersion_of_closure M hM, ?_, ?_⟩
  · rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hinj : Function.Injective (OMA.S_mo_325927.incl M).toRingHom :=
      MonoidAlgebra.mapDomain_injective M.subtype_injective
    have hx0 : x = 0 := hinj (by simpa using hx)
    rw [hx0]
    exact zero_mem _
  · refine ⟨OMA.S_mo_325927.Proof.actionMap M, ?_, ?_, ?_⟩
    · apply MonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          OMA.S_mo_325927.Proof.actionMap_single, Bialgebra.comulAlgHom_apply,
          MonoidAlgebra.of_apply, MonoidAlgebra.isGroupLikeElem_single_one,
          IsGroupLikeElem.comul_eq_tmul_self]
        rfl
      · ext
    · apply MonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          OMA.S_mo_325927.Proof.actionMap_single, Bialgebra.counitAlgHom_apply,
          MonoidAlgebra.of_apply, MonoidAlgebra.isGroupLikeElem_single_one,
          IsGroupLikeElem.counit_eq_one]
        erw [Algebra.TensorProduct.lid_tmul, one_smul]
      · ext
    · apply MonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          OMA.S_mo_325927.Proof.actionMap_single, Bialgebra.comulAlgHom_apply,
          OMA.S_mo_325927.incl, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self]
        rfl
      · ext
