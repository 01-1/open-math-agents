import OMAStatements.S_mo_428174
import Mathlib

open OMA.S_mo_428174 NumberField

private lemma exists_basis_fractionalIdeal {K : Type} [Field K] [NumberField K]
    (a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (ha : a ≠ 0) :
    Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ (fractionalIdealZSubmodule a)) := by
  let A := fractionalIdealZSubmodule a
  obtain ⟨c, hc_mem, hc_int⟩ := a.2
  have hc_ne : (c : K) ≠ 0 := by
    intro h
    have h0 : c = 0 := by simpa using h
    subst h0
    exact nonZeroDivisors.coe_ne_zero ⟨0, hc_mem⟩ rfl
  have hc_val : ∀ x : A, ∃ y : 𝓞 K, (y : K) = (c : K) * (x : K) := by
    intro x
    obtain ⟨y, hy⟩ := hc_int x.1 x.2
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  let φ : A →ₗ[ℤ] 𝓞 K :=
    { toFun := fun x => Classical.choose (hc_val x)
      map_add' := fun x y => by
        apply RingOfIntegers.ext
        have hx := Classical.choose_spec (hc_val x)
        have hy := Classical.choose_spec (hc_val y)
        have hxy := Classical.choose_spec (hc_val (x + y))
        rw [hxy, Submodule.coe_add, mul_add]
        exact congrArg₂ (· + ·) hx.symm hy.symm
      map_smul' := fun r x => by
        apply RingOfIntegers.ext
        have hx := Classical.choose_spec (hc_val x)
        have hrx := Classical.choose_spec (hc_val (r • x))
        simp only [RingHom.id_apply]
        rw [hrx, Submodule.coe_smul, mul_smul_comm]
        exact (congrArg (r • ·) hx.symm).trans
          (map_zsmul (algebraMap (𝓞 K) K) r (Classical.choose (hc_val x))).symm }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    have hx := Classical.choose_spec (hc_val x)
    have hy := Classical.choose_spec (hc_val y)
    have h1 : (c : K) * (x : K) = (c : K) * (y : K) := by
      rw [← hx, ← hy]
      exact congrArg Subtype.val hxy
    exact mul_left_cancel₀ hc_ne h1
  let e : A ≃ₗ[ℤ] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
  have : Module.Free ℤ A := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ A := Module.Finite.equiv e.symm
  have ha_ne : (a : Submodule (𝓞 K) K) ≠ ⊥ := by
    intro h
    apply ha
    apply FractionalIdeal.coeToSubmodule_injective
    simpa using h
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha_ne
  let ψ : 𝓞 K →ₗ[ℤ] A :=
    { toFun := fun r => ⟨r • x₀, a.coeToSubmodule.smul_mem r hx₀_mem⟩
      map_add' := fun r s => by
        apply Subtype.ext
        simp [add_smul]
      map_smul' := fun n r => by
        apply Subtype.ext
        simp [Algebra.smul_def]
        ring }
  have hψ_inj : Function.Injective ψ := by
    intro r s hrs
    have h1 : (r : K) * x₀ = (s : K) * x₀ := by
      have := congrArg Subtype.val hrs
      simpa [ψ, Algebra.smul_def] using this
    exact Subtype.ext (mul_right_cancel₀ hx₀_ne h1)
  have hle1 : Module.finrank ℤ A ≤ Module.finrank ℤ (𝓞 K) :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hle2 : Module.finrank ℤ (𝓞 K) ≤ Module.finrank ℤ A :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrank : Module.finrank ℤ A = Module.finrank ℚ K := by
    have h1 : Module.finrank ℤ A = Module.finrank ℤ (𝓞 K) := le_antisymm hle1 hle2
    rw [h1, NumberField.RingOfIntegers.rank]
  exact ⟨(Module.finBasis ℤ A).reindex (finCongr hrank)⟩

private lemma pseudobasis_basis {K : Type} [Field K] [NumberField K]
    {m n : ℕ} (v : Fin n → (Fin m → K)) (hv : LinearIndependent K v)
    (a : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (b : (i : Fin n) → Module.Basis (Fin (Module.finrank ℚ K)) ℤ (fractionalIdealZSubmodule (a i))) :
    ∃ B : Module.Basis (Fin n × Fin (Module.finrank ℚ K)) ℤ (pseudobasisModule v a),
      ∀ i j, (B (i, j) : Fin m → K) = ((b i j : K) • v i) := by
  let f : Fin n × Fin (Module.finrank ℚ K) → pseudobasisModule v a := fun p =>
    ⟨(b p.1 p.2 : K) • v p.1,
      Submodule.mem_iSup_of_mem p.1 ⟨b p.1 p.2, (b p.1 p.2).2, rfl⟩⟩
  have hli : LinearIndependent ℤ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hg_coe : (∑ q : Fin n × Fin (Module.finrank ℚ K), g q • (f q : Fin m → K)) = 0 := by
      have := congrArg Subtype.val hg
      simpa using this
    have hsum : (∑ i : Fin n, (∑ j : Fin (Module.finrank ℚ K), (g (i, j) : K) * (b i j : K)) • v i) = 0 := by
      rw [← hg_coe]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f]
      rw [← Int.cast_smul_eq_zsmul K, smul_smul]
    have hcoeff := (Fintype.linearIndependent_iff.mp hv) _ hsum p.1
    have hsub : (∑ j : Fin (Module.finrank ℚ K), g (p.1, j) • b p.1 j) = 0 := by
      apply Subtype.ext
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul,
        ZeroMemClass.coe_zero] using hcoeff
    exact (Fintype.linearIndependent_iff.mp (b p.1).linearIndependent) _ hsub p.2
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range f) := by
    intro x _
    have hx : (x : Fin m → K) ∈ pseudobasisModule v a := x.2
    have hsub : pseudobasisModule v a ≤
        Submodule.map (pseudobasisModule v a).subtype (Submodule.span ℤ (Set.range f)) := by
      refine iSup_le fun i => ?_
      rintro y ⟨α, hα, rfl⟩
      have hα_span : (⟨α, hα⟩ : fractionalIdealZSubmodule (a i)) =
          ∑ j : Fin (Module.finrank ℚ K), (b i).repr ⟨α, hα⟩ j • b i j :=
        ((b i).sum_repr ⟨α, hα⟩).symm
      have hα_K : α = ∑ j : Fin (Module.finrank ℚ K), ((b i).repr ⟨α, hα⟩ j : K) * (b i j : K) := by
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul] using
          congrArg Subtype.val hα_span
      refine ⟨∑ j : Fin (Module.finrank ℚ K), (b i).repr ⟨α, hα⟩ j • f (i, j),
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩), ?_⟩
      simp only [Submodule.subtype_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, f,
        LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
      conv_rhs => rw [hα_K]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul K, smul_smul]
    obtain ⟨y, hy, hyx⟩ := hsub hx
    have : x = y := Subtype.ext hyx.symm
    rwa [this]
  refine ⟨Module.Basis.mk hli hspan, fun i j => ?_⟩
  simp [Module.Basis.mk_apply, f]

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n _ v hv a ha
  exact ⟨fun i => exists_basis_fractionalIdeal (a i) (ha i),
    fun b => pseudobasis_basis v hv a b⟩
