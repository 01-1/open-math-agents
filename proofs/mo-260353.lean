import OMAStatements.S_mo_260353

open LinearMap

section

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Stabilization on the image of the idempotence defect gives stabilization on the whole module. -/
private theorem exists_stable_powers (f : Module.End A M)
    [IsNoetherian A (f * f - f).range] [IsArtinian A (f * f - f).range] :
    ∃ m : ℕ, (f ^ m).ker = (f ^ (m + 1)).ker ∧
      (f ^ m).range = (f ^ (m + 1)).range := by
  let g : Module.End A M := f * f - f
  let D := g.range
  have hcomm : Commute f g :=
    ((Commute.refl f).mul_right (Commute.refl f)).sub_right (Commute.refl f)
  have hD : ∀ x ∈ D, f x ∈ D := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (congrArg (fun T : Module.End A M => T x) hcomm.eq).symm⟩
  let q : Module.End A D := f.restrict hD
  have pow_coe (m : ℕ) (x : D) : ((q ^ m) x : M) = (f ^ m) x := by
    change ((f.restrict hD ^ m) x : M) = (f ^ m) x
    rw [Module.End.pow_restrict m hD]
    rfl
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian A D from inferInstance) q.iterateKer
  obtain ⟨l, hl⟩ := IsArtinian.monotone_stabilizes q.iterateRange
  let n := max k l
  have hk' : (q ^ n).ker = (q ^ (n + 2)).ker :=
    (hk n (le_max_left k l)).symm.trans (hk (n + 2) ((le_max_left k l).trans (by omega)))
  have hl' : (q ^ n).range = (q ^ (n + 2)).range :=
    (hl n (le_max_right k l)).symm.trans (hl (n + 2) ((le_max_right k l).trans (by omega)))
  have hdiff (x : M) : (f ^ n) (g x) = (f ^ (n + 2)) x - (f ^ (n + 1)) x := by
    simp only [g, LinearMap.sub_apply, map_sub, pow_succ f (n + 1), pow_succ f n,
      Module.End.mul_apply]
  refine ⟨n + 1, le_antisymm (f.iterateKer.monotone (Nat.le_succ (n + 1))) ?_,
    le_antisymm ?_ (f.iterateRange.monotone (Nat.le_succ (n + 1)))⟩
  · intro x hx
    let z : D := ⟨g x, mem_range_self g x⟩
    have hz : (q ^ (n + 2)) z = 0 := Subtype.ext (by
      change ((q ^ (n + 2)) z : M) = 0
      rw [pow_coe, show (z : M) = g x from rfl, ← Module.End.mul_apply,
        (hcomm.pow_left (n + 2)).eq, Module.End.mul_apply, mem_ker.mp hx, map_zero])
    have hzn : z ∈ (q ^ n).ker := hk'.symm ▸ mem_ker.mpr hz
    have h0 : ((q ^ n) z : M) = 0 := congrArg Subtype.val (mem_ker.mp hzn)
    rw [pow_coe, show (z : M) = g x from rfl, hdiff, mem_ker.mp hx, zero_sub, neg_eq_zero] at h0
    exact mem_ker.mpr h0
  · rintro _ ⟨x, rfl⟩
    let z : D := ⟨g x, mem_range_self g x⟩
    obtain ⟨y, hy⟩ : (q ^ n) z ∈ (q ^ (n + 2)).range := hl' ▸ mem_range_self _ _
    have hy' : ((q ^ (n + 2)) y : M) = ((q ^ n) z : M) := congrArg Subtype.val hy
    rw [pow_coe, pow_coe, show (z : M) = g x from rfl, hdiff] at hy'
    exact ⟨x - (y : M), by rw [map_sub, hy', sub_sub_cancel]⟩

/-- The Fitting decomposition makes an endomorphism with stable powers clean. -/
private theorem clean_of_stable_powers (f : Module.End A M) (n : ℕ)
    (hker : (f ^ n).ker = (f ^ (n + 1)).ker)
    (hrange : (f ^ n).range = (f ^ (n + 1)).range) :
    ∃ u e : Module.End A M, IsUnit u ∧ e * e = e ∧ f = u + e := by
  let K := (f ^ n).ker
  let L := (f ^ n).range
  have hK : ∀ x ∈ K, f x ∈ K := by
    intro x hx
    change (f ^ n) (f x) = 0
    rw [← Module.End.mul_apply, ← pow_succ]
    exact mem_ker.mp (hker ▸ hx)
  have hL : ∀ x ∈ L, f x ∈ L := by
    rintro _ ⟨x, rfl⟩
    change f ((f ^ n) x) ∈ (f ^ n).range
    rw [hrange, ← Module.End.mul_apply, ← pow_succ']
    exact mem_range_self _ _
  let g : Module.End A K := f.restrict hK
  let h : Module.End A L := f.restrict hL
  have hbij : Function.Bijective h := by
    refine ⟨ker_eq_bot.mp (ker_eq_bot'.mpr ?_), ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩⟩ hx
      have hx0 : f ((f ^ n) x) = 0 := congrArg Subtype.val hx
      have hx' : x ∈ (f ^ (n + 1)).ker := by
        simpa only [mem_ker, pow_succ', Module.End.mul_apply] using hx0
      exact Subtype.ext (mem_ker.mp (hker.symm ▸ hx'))
    · intro y
      obtain ⟨x, hx⟩ : (y : M) ∈ (f ^ (n + 1)).range := hrange ▸ y.property
      refine ⟨⟨(f ^ n) x, mem_range_self _ _⟩, Subtype.ext ?_⟩
      change f ((f ^ n) x) = (y : M)
      simpa only [pow_succ', Module.End.mul_apply] using hx
  have pow_coe (x : L) : ((h ^ n) x : M) = (f ^ n) x := by
    change ((f.restrict hL ^ n) x : M) = (f ^ n) x
    rw [Module.End.pow_restrict n hL]
    rfl
  have hpow : Function.Bijective (h ^ n) := by
    simpa only [Module.End.coe_pow] using hbij.iterate n
  have hKL : IsCompl K L := by
    refine ⟨Submodule.disjoint_def.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr ?_⟩
    · intro x hxK hxL
      let y : L := ⟨x, hxL⟩
      have hy : (h ^ n) y = (h ^ n) 0 := Subtype.ext (by
        rw [pow_coe, map_zero]
        exact mem_ker.mp hxK)
      exact congrArg Subtype.val (hpow.injective hy)
    · intro x
      obtain ⟨y, hy⟩ := hpow.surjective (⟨(f ^ n) x, mem_range_self _ _⟩ : L)
      have hy' : (f ^ n) (y : M) = (f ^ n) x :=
        (pow_coe y).symm.trans (congrArg Subtype.val hy)
      exact ⟨x - (y : M), y, mem_ker.mpr (by rw [map_sub, hy', sub_self]), y.property,
        sub_add_cancel _ _⟩
  have hg : IsNilpotent g := by
    refine ⟨n, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    change ((f.restrict hK ^ n) x : M) = 0
    rw [Module.End.pow_restrict n hK]
    exact mem_ker.mp x.property
  let c := K.prodEquivOfIsCompl L hKL
  let φ : Module.End A K × Module.End A L →+* Module.End A M :=
    c.conjRingEquiv.toRingHom.comp (prodMapRingHom A K L)
  have hf : f = φ (g, h) := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := c.surjective x
    change f (c p) = (c.conjRingEquiv (g.prodMap h)) (c p)
    rw [LinearEquiv.conjRingEquiv_apply_apply, c.symm_apply_apply]
    change f ((p.1 : M) + (p.2 : M)) = f (p.1 : M) + f (p.2 : M)
    exact map_add f _ _
  let e : Module.End A K × Module.End A L := (1, 0)
  let u : Module.End A K × Module.End A L := (g - 1, h)
  have hu : IsUnit u := Prod.isUnit_iff.mpr
    ⟨hg.isUnit_sub_one, ⟨GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofBijective h hbij), rfl⟩⟩
  have he : e * e = e := by simp [e, Prod.mul_def]
  have hsum : (g, h) = u + e := by simp [u, e, Prod.add_def]
  exact ⟨φ u, φ e, hu.map φ, by rw [← map_mul, he], by rw [hf, hsum, map_add]⟩

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260353.main) := by
  rintro ⟨R, s, -, hnot, hs⟩
  let _ : Ring R := s
  apply hnot
  intro x
  let S : Ideal Rᵐᵒᵖ := sSup {I : Ideal Rᵐᵒᵖ | IsAtom I}
  have : IsSemisimpleModule Rᵐᵒᵖ S := by
    change IsSemisimpleModule Rᵐᵒᵖ ↥(sSup {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ | IsAtom I})
    rw [sSup_eq_iSup]
    apply isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
    intro I hI
    have : IsSimpleModule Rᵐᵒᵖ I := isSimpleModule_iff_isAtom.mpr hI
    infer_instance
  let ρ := (RingEquiv.opOp R).trans (RingEquiv.moduleEndSelf Rᵐᵒᵖ)
  let f := ρ x
  -- The image of multiplication by the defect is a cyclic submodule of the socle.
  have hle : (f * f - f).range ≤ S := by
    rintro _ ⟨z, rfl⟩
    change (ρ x * ρ x - ρ x) z ∈ S
    rw [← map_mul, ← map_sub]
    change z * MulOpposite.op (x * x - x) ∈ S
    exact S.mul_mem_left z (hs x)
  have : IsSemisimpleModule Rᵐᵒᵖ (f * f - f).range :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite Rᵐᵒᵖ (f * f - f).range := Module.Finite.range _
  obtain ⟨n, hk, hr⟩ := exists_stable_powers f
  obtain ⟨u, e, hu, he, hsum⟩ := clean_of_stable_powers f n hk hr
  refine ⟨ρ.symm u, ρ.symm e, hu.map ρ.symm, by rw [← map_mul, he], ?_⟩
  rw [← map_add, ← hsum]
  exact (ρ.symm_apply_apply x).symm
