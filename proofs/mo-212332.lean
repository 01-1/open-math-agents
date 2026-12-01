import OMAStatements.S_mo_212332

open scoped Pointwise

namespace OMA.X_mo_212332

open OMA.S_mo_212332

variable {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))

private theorem mem_auto (a : Equiv.Perm (Idx r s n)) :
    a ∈ autotopismGroup L ↔ (∀ t : Fin 3, a • (blk t : Set (Idx r s n)) = blk t) ∧
      a • cells L = cells L := by
  simp only [autotopismGroup, Subgroup.mem_inf, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]

private theorem auto_le_para : autotopismGroup L ≤ autoparatopismGroup L := by
  intro a ha
  obtain ⟨hblk, hcell⟩ := (mem_auto L a).1 ha
  change a ∈ _ ⊓ _
  refine Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr ?_, MulAction.mem_stabilizer_iff.mpr hcell⟩
  change a • blocks r s n = blocks r s n
  ext x
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    change a • (blk t : Set (Idx r s n)) ∈ blocks r s n
    rw [hblk]
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨blk t, ⟨t, rfl⟩, hblk t⟩

private theorem conj_auto {a g : Equiv.Perm (Idx r s n)}
    (ha : a ∈ autotopismGroup L) (hg : g ∈ autoparatopismGroup L) :
    g * a * g⁻¹ ∈ autotopismGroup L := by
  obtain ⟨hblk, hcell⟩ := (mem_auto L a).1 ha
  have hginv := (autoparatopismGroup L).inv_mem hg
  have hs : g⁻¹ • blocks r s n = blocks r s n :=
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hginv).1
  have hc : g • cells L = cells L :=
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hg).2
  apply (mem_auto L _).2
  constructor
  · intro t
    have hm : g⁻¹ • (blk t : Set (Idx r s n)) ∈ blocks r s n := by
      rw [← hs]
      exact Set.smul_mem_smul_set ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hm
    change (blk u : Set (Idx r s n)) = g⁻¹ • blk t at hu
    rw [mul_smul, mul_smul, ← hu, hblk, hu, smul_inv_smul]
  · have hc' : g⁻¹ • cells L = cells L :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hginv).2
    simp only [mul_smul, hc', hcell, hc]

private theorem impossible (eA : autotopismGroup L ≃* Multiplicative (ZMod 2))
    (eP : autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) : False := by
  let inc := Subgroup.inclusion (auto_le_para L)
  let j : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) :=
    eP.toMonoidHom.comp (inc.comp eA.symm.toMonoidHom)
  have hinj : Function.Injective j :=
    eP.injective.comp ((Subgroup.inclusion_injective (auto_le_para L)).comp eA.symm.injective)
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by decide
  have hju : j u ≠ 1 := fun h => hu (hinj (h.trans (map_one j).symm))
  have htwo : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = u := by decide
  have hcenter : ∀ σ : Equiv.Perm (Fin 3), (∀ τ, τ * σ = σ * τ) → σ = 1 := by decide
  apply hju (hcenter _ ?_)
  intro g
  let g' := eP.symm g
  let a := eA.symm u
  let v : autotopismGroup L :=
    ⟨g'.val * a.val * g'.val⁻¹, conj_auto L a.property g'.property⟩
  have hv : j (eA v) = g * j u * g⁻¹ := by
    have he : inc v = g' * inc a * g'⁻¹ := by
      apply Subtype.ext
      rfl
    change eP (inc (eA.symm (eA v))) = g * eP (inc a) * g⁻¹
    rw [MulEquiv.symm_apply_apply, he, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  rcases htwo (eA v) with h | h
  · rw [h, map_one] at hv
    have heq : j u = 1 := by calc
      j u = g⁻¹ * (g * j u * g⁻¹) * g := by group
      _ = 1 := by simp [← hv]
    exact (hju heq).elim
  · rw [h] at hv
    calc
      g * j u = (g * j u * g⁻¹) * g := by group
      _ = j u * g := by rw [← hv]

end OMA.X_mo_212332

open OMA.X_mo_212332 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, hm⟩
  obtain ⟨r, s, n, L, _, ⟨eA⟩, ⟨eP⟩, _⟩ := hm.1
  exact impossible L eA eP
