import OMAStatements.S_mo_391773

open scoped TensorProduct

namespace OMA.P_mo_391773

open OMA.S_mo_391773

theorem main_proof : ∀ (k : Type*) [Field k] (n : ℕ) (m : Ideal (Poly k n)) [m.IsMaximal]
    [FiniteDimensional k (Poly k n ⧸ m)] [Algebra.IsSeparable k (Poly k n ⧸ m)],
    ∃ e : AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) ≃ₐ[AlgebraicClosure k]
        (BasePoly k n ⧸ overIdeal k n m),
      ∀ (a : AlgebraicClosure k) (f : Poly k n),
        e (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk _ (a ⊗ₜ[k] f) := by
  intro k _ n m hm hfin hsep
  let K := AlgebraicClosure k
  let L := Poly k n ⧸ m
  let inc : Poly k n →+* BasePoly k n :=
    (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom
  let I₀ : Ideal (BasePoly k n) := m.map inc
  let e₀ : K ⊗[k] L ≃ₐ[K] (BasePoly k n ⧸ I₀) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := k) K (Poly k n) K m
  have hover : overIdeal k n m = I₀.jacobson := by
    unfold overIdeal
    rw [Ideal.jacobson]
    congr 1
    ext M
    constructor
    · rintro ⟨hM, hcom⟩
      exact ⟨Ideal.map_le_iff_le_comap.mpr (le_of_eq hcom.symm), hM⟩
    · rintro ⟨hle, hM⟩
      refine ⟨hM, ?_⟩
      have hne : M.comap inc ≠ ⊤ := by
        intro htop
        apply hM.ne_top
        rw [Ideal.eq_top_iff_one] at htop ⊢
        simpa using htop
      exact (hm.eq_of_le hne (Ideal.map_le_iff_le_comap.mp hle)).symm
  have hjac_tens : Ideal.jacobson (R := K ⊗[k] L) ⊥ = ⊥ := by
    let : Field L := Ideal.Quotient.field m
    have : Algebra.FormallyUnramified k L := Algebra.FormallyUnramified.of_isSeparable k L
    have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.of_finiteType k L
    have hred : IsReduced (K ⊗[k] L) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] L)
    have : IsArtinianRing (K ⊗[k] L) := isArtinian_of_tower K inferInstance
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := K ⊗[k] L)
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    have hpow : x ^ N = 0 := by
      rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hN]
      exact Ideal.pow_mem_pow hx N
    exact IsNilpotent.eq_zero ⟨N, hpow⟩
  have hjac_quot : Ideal.jacobson (R := BasePoly k n ⧸ I₀) ⊥ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    have hx' : e₀.symm x ∈ Ideal.jacobson (R := K ⊗[k] L) ⊥ := by
      rw [Ideal.mem_jacobson_iff] at hx ⊢
      intro y
      obtain ⟨z, hz⟩ := hx (e₀ y)
      refine ⟨e₀.symm z, ?_⟩
      rw [Ideal.mem_bot] at hz ⊢
      have h0 := congrArg e₀.symm hz
      simpa using h0
    rw [hjac_tens, Ideal.mem_bot] at hx'
    exact e₀.symm.injective (by simpa using hx')
  have h_eq : I₀ = overIdeal k n m := by
    rw [hover]
    exact (Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot.mpr hjac_quot).symm
  refine ⟨e₀.trans (Ideal.quotientEquivAlgOfEq K h_eq), ?_⟩
  intro a f
  simp only [AlgEquiv.trans_apply]
  have he₀ : e₀ (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk I₀ (a ⊗ₜ[k] f) :=
    (AlgEquiv.eq_symm_apply e₀).mp
      (Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul (R := k) K (Poly k n) K m a f).symm
  rw [he₀, Ideal.quotientEquivAlgOfEq_mk]

end OMA.P_mo_391773

theorem OMA.solution : type_of% @OMA.S_mo_391773.main :=
  OMA.P_mo_391773.main_proof
