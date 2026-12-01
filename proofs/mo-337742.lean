import OMAStatements.S_mo_337742

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_337742.main := by
  intro F K L V _ _ _ _ _ _ _ _ _ _ H
  classical
  constructor
  intro S
  let Sₖ := S.baseChange K
  obtain ⟨Tₖ, hcompl⟩ := exists_isCompl Sₖ
  have hsubcompl : IsCompl (Sₖ : Submodule K (K ⊗[F] V))
      (Tₖ : Submodule K (K ⊗[F] V)) := LieSubmodule.isCompl_toSubmodule.mpr hcompl
  let π := (Sₖ : Submodule K (K ⊗[F] V)).projection Tₖ hsubcompl
  have hπmem (z) : π z ∈ Sₖ := Submodule.projection_apply_mem hsubcompl z
  have hπfix (z) (hz : z ∈ Sₖ) : π z = z :=
    Submodule.projection_apply_of_mem_left hsubcompl hz
  have hπzero (z) (hz : z ∈ Tₖ) : π z = 0 :=
    Submodule.projection_apply_of_mem_right hsubcompl hz
  have hπlie (a : K ⊗[F] L) (z : K ⊗[F] V) : π ⁅a, z⁆ = ⁅a, π z⁆ := by
    have hdiff : z - π z ∈ Tₖ := Submodule.projection_apply_eq_zero_iff hsubcompl |>.mp (by
      change π (z - π z) = 0
      rw [map_sub, hπfix _ (hπmem z), sub_self])
    calc
      π ⁅a, z⁆ = π (⁅a, π z⁆ + ⁅a, z - π z⁆) := by
        have he : π z + (z - π z) = z := by abel
        rw [← lie_add a (π z) (z - π z), he]
      _ = ⁅a, π z⁆ := by
        rw [map_add, hπfix _ (Sₖ.lie_mem (hπmem z)),
          hπzero _ (Tₖ.lie_mem hdiff), add_zero]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  let σ : K ⊗[F] V →ₗ[F] V :=
    (TensorProduct.lid F V).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  have hσtmul (a : K) (v : V) : σ (a ⊗ₜ[F] v) = l a • v := by simp [σ]
  have hσlie (a : L) (z : K ⊗[F] V) :
      σ ⁅(1 : K) ⊗ₜ[F] a, z⁆ = ⁅a, σ z⁆ := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k v => simp [hσtmul, lie_smul]
    | add x y hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add]
  have hσmem (z : K ⊗[F] V) (hz : z ∈ Sₖ) : σ z ∈ S := by
    obtain ⟨y, rfl⟩ : z ∈ LinearMap.range ((S : Submodule F V).subtype.baseChange K) := hz
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul k v =>
      simpa [hσtmul] using S.smul_mem (l k) v.property
    | add x y hx hy =>
      rw [map_add, map_add]
      exact S.add_mem hx hy
  let r : V →ₗ[F] V :=
    σ.comp ((π.restrictScalars F).comp (TensorProduct.mk F K V 1))
  have hr (v) : r v = σ (π ((1 : K) ⊗ₜ[F] v)) := rfl
  have hrmem (v) : r v ∈ S := hσmem _ (hπmem _)
  have hrfix (v) (hv : v ∈ S) : r v = v := by
    rw [hr, hπfix _ (S.tmul_mem_baseChange_of_mem (1 : K) hv), hσtmul, hl, one_smul]
  have hrlie (a : L) (v : V) : r ⁅a, v⁆ = ⁅a, r v⁆ := by
    rw [hr, hr]
    rw [← hσlie]
    congr 1
    rw [← hπlie]
    simp
  let T : LieSubmodule F L V :=
    { LinearMap.ker r with
      lie_mem := by
        intro a v hv
        change r v = 0 at hv
        change r ⁅a, v⁆ = 0
        rw [hrlie, hv, lie_zero] }
  refine ⟨T, isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    apply le_antisymm ?_ bot_le
    intro v hv
    change v ∈ S ∧ v ∈ T at hv
    have hz : r v = 0 := hv.2
    change v = 0
    exact (hrfix v hv.1).symm.trans hz
  · rw [codisjoint_iff]
    apply le_antisymm le_top ?_
    intro v _
    apply (LieSubmodule.mem_sup S T v).mpr
    refine ⟨r v, hrmem v, v - r v, ?_, by abel⟩
    change r (v - r v) = 0
    rw [map_sub, hrfix _ (hrmem v), sub_self]
