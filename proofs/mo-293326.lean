import OMAStatements.S_mo_293326
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic.NormNum

open CategoryTheory CategoryTheory.Limits
open TopRep ContRepresentation ContinuousCohomology

namespace OMA.S_mo_293326

universe u

private theorem subgroup_is_subquotient {A : Type*} [AddCommGroup A]
    {P : GroupProperty} (h : IsSubgroupOf P A) : IsSubquotientOf P A := by
  obtain ⟨B, hB, hP, f, hf⟩ := h
  let e : A ≃+ f.range := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ e ↦ hf (congrArg Subtype.val e), f.rangeRestrict_surjective⟩
  exact ⟨B, hB, hP, f.range, e.symm.toAddMonoidHom, e.symm.surjective⟩

private theorem fg_of_subquotient {A : Type*} [AddCommGroup A]
    (h : IsSubquotientOf FinitelyGenerated A) : AddGroup.FG A := by
  obtain ⟨B, _, hB, S, f, hf⟩ := h
  let : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr hB
  let : Module.Finite ℤ S := Module.Finite.of_injective S.subtype.toIntLinearMap
    Subtype.val_injective
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_surjective f.toIntLinearMap hf)

private theorem circle_torsion_divisible : TorsionDivisible (AddCircle (1 : ℚ)) := by
  constructor
  · intro a
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, q.den_pos, ?_⟩
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨q.num, by rw [zsmul_one, nsmul_eq_mul, Rat.den_mul_eq_num]⟩
  · intro n hn a
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨((q / n : ℚ) : AddCircle (1 : ℚ)), ?_⟩
    change n • ((q / n : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ))
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Characters separate points. The torsion subgroup of the ambient product remains divisible. -/
private theorem torsion_embeds {A : Type*} [AddCommGroup A] (hA : IsAddTorsion A) :
    IsSubgroupOf TorsionDivisible A := by
  let B := CharacterModule A → AddCircle (1 : ℚ)
  let f : A →+ B :=
    { toFun := fun a c ↦ c a
      map_zero' := by funext c; exact map_zero c
      map_add' := by intro a b; funext c; exact map_add c a b }
  have hf : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun a ha ↦
      CharacterModule.eq_zero_of_character_apply (congrFun ha)
  let S := AddCommGroup.torsion B
  have hS : TorsionDivisible S := by
    constructor
    · intro x
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.property
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩
    · intro n hn x
      have hdiv : Function.Surjective (fun b : B ↦ n • b) := by
        intro a
        choose b hb using fun c ↦ circle_torsion_divisible.2 n hn (a c)
        exact ⟨b, funext hb⟩
      obtain ⟨y, hy⟩ := hdiv x.val
      change n • y = x.val at hy
      obtain ⟨k, hk, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.property
      have hyt : y ∈ S := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨k * n, Nat.mul_pos hk (Nat.pos_of_ne_zero hn), by rw [Nat.mul_comm, mul_nsmul, hy, hx]⟩
      exact ⟨⟨y, hyt⟩, Subtype.ext hy⟩
  exact ⟨S, inferInstance, hS, f.codRestrict S (fun a ↦ f.isOfFinAddOrder (hA a)),
    fun _ _ e ↦ hf (congrArg Subtype.val e)⟩

private theorem compact_map_discrete {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [DiscreteTopology A] : DiscreteTopology C(X, A) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun f ↦ ?_
  have hr := isCompact_iff_finite.mp (isCompact_range f.continuous)
  have he : ({f} : Set C(X, A)) =
      ⋂ a ∈ Set.range f, {g : C(X, A) | Set.MapsTo g (f ⁻¹' {a}) {a}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl a _ x hx
      exact hx
    · intro h
      exact ContinuousMap.ext fun x ↦ h (f x) ⟨x, rfl⟩ (Set.mem_preimage.mpr rfl)
  rw [he]
  exact hr.isOpen_biInter fun a _ ↦ ContinuousMap.isOpen_setOfPred_mapsTo
    ((isClosed_discrete ({a} : Set A)).preimage f.continuous).isCompact
    (isOpen_discrete _)

private theorem compact_map_torsion {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] [IsTopologicalAddGroup A]
    (hA : IsAddTorsion A) : IsAddTorsion C(X, A) := by
  classical
  intro f
  let s := (isCompact_iff_finite.mp (isCompact_range f.continuous)).toFinset
  let n := ∏ a ∈ s, addOrderOf a
  have hn : 0 < n := Finset.prod_pos fun a _ ↦ (hA a).addOrderOf_pos
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ContinuousMap.ext fun x ↦ ?_⟩
  change n • f x = 0
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  exact Finset.dvd_prod_of_mem addOrderOf (by simp [s])

private theorem resolution_torsion {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (M : TopRep.{u} ℤ G) [DiscreteTopology M]
    (hM : IsAddTorsion M) (n : ℕ) :
    DiscreteTopology (M.resolutionX n) ∧ IsAddTorsion (M.resolutionX n) := by
  induction n with
  | zero => exact ⟨inferInstance, hM⟩
  | succ n ih =>
    obtain ⟨hdiscrete, htorsion⟩ := ih
    change DiscreteTopology C(G, M.resolutionX n) ∧ IsAddTorsion C(G, M.resolutionX n)
    exact ⟨compact_map_discrete, compact_map_torsion htorsion⟩

/-- The underlying kernel and quotient used by the topological-module homology. -/
private def leftData {R : Type*} [Ring R] [TopologicalSpace R]
    (S : ShortComplex (TopModuleCat R)) : S.LeftHomologyData :=
  ⟨_, _, _, _, TopModuleCat.kerι_comp _, TopModuleCat.isLimitKer _,
    by simp, TopModuleCat.isColimitCoker _⟩

private theorem cohomology_torsion {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (M : TopRep.{u} ℤ G) [DiscreteTopology M]
    (hM : IsAddTorsion M) (i : ℕ) : IsAddTorsion (continuousCohomology i M) := by
  let S := M.homogeneousCochains.sc i
  let D := leftData S
  have hcochain : IsAddTorsion S.X₂ := by
    change IsAddTorsion (TopRep.invariants (M.resolution'.X i))
    intro x
    obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((resolution_torsion M hM (i + 1)).2 x.val)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩
  have hk : IsAddTorsion D.K := by
    intro x
    obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hcochain x.val)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩
  have hq : Function.Surjective D.π.hom := TopModuleCat.cokerπ_surjective _
  let e : D.H ≃L[ℤ] continuousCohomology i M := D.homologyIso.symm.toContinuousLinearEquiv
  exact IsAddTorsion.of_surjective
    (f := e.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp D.π.hom.toLinearMap.toAddMonoidHom)
    (e.surjective.comp hq) hk

private def DiscCircle := AddCircle (1 : ℚ)

private instance : AddCommGroup DiscCircle := inferInstanceAs (AddCommGroup (AddCircle (1 : ℚ)))
private instance : TopologicalSpace DiscCircle := ⊥
private instance : DiscreteTopology DiscCircle := ⟨rfl⟩
private instance : ContinuousSMul ℤ DiscCircle := ⟨continuous_of_discreteTopology⟩

private abbrev C₂ := Multiplicative (ZMod 2)

private def generator : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private theorem generator_ne_one : generator ≠ 1 := by decide

private theorem generator_sq : generator * generator = 1 := by decide

private theorem c₂_cases (g : C₂) : g = 1 ∨ g = generator :=
  (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) g.toAdd

/-- The nonidentity element of the two-element group acts by negation on the rational circle. -/
private noncomputable abbrev signRep : TopRep ℤ C₂ := TopRep.of <|
  ContRepresentation.ofMonoidHom (V := DiscCircle)
    { toFun := fun g ↦ if g = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro g h
        rcases c₂_cases g with rfl | rfl <;> rcases c₂_cases h with rfl | rfl <;>
          simp only [mul_one, one_mul, generator_sq, generator_ne_one, ↓reduceIte]
        ext z
        simp }

private theorem sign_action (g : C₂) (x : DiscCircle) :
    signRep.ρ g x = if g = 1 then x else -x := by
  change (if g = 1 then (1 : DiscCircle →L[ℤ] DiscCircle) else -1) x = _
  split_ifs <;> simp

private theorem sign_invariant_iff (x : DiscCircle) :
    x ∈ signRep.ρ.invariants ↔ (2 : ℕ) • x = 0 := by
  rw [ContRepresentation.mem_invariants]
  constructor
  · intro h
    have hneg := (sign_action generator x).trans (if_neg generator_ne_one)
    have hx : -x = x := hneg.symm.trans (h generator)
    rw [two_nsmul]
    calc
      x + x = -x + x := congrArg (· + x) hx.symm
      _ = 0 := neg_add_cancel x
  · intro hx g
    refine (sign_action g x).trans ?_
    split_ifs
    · rfl
    · exact (neg_eq_iff_add_eq_zero).2 (by simpa only [two_nsmul] using hx)

private theorem half_nonzero :
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h
  rw [zsmul_one] at hk
  have hh := congrArg Rat.den hk
  norm_num at hh

private theorem not_preserves_torsion_divisible :
    ¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible := by
  intro h
  have hH := h C₂ signRep continuous_of_discreteTopology circle_torsion_divisible 0
  let e := (ContinuousCohomology.zeroIso signRep).toContinuousLinearEquiv
  let x : DiscCircle := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hx : x ∈ signRep.ρ.invariants := (sign_invariant_iff x).mpr (by
    change (2 : ℕ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩)
  obtain ⟨y, hy⟩ := hH.2 2 (by decide) (e.symm ⟨x, hx⟩)
  change (2 : ℕ) • y = e.symm ⟨x, hx⟩ at hy
  have he : (2 : ℕ) • e y = ⟨x, hx⟩ := by
    rw [← map_nsmul, hy, e.apply_symm_apply]
  have hz := (sign_invariant_iff (e y).val).mp (e y).property
  exact half_nonzero ((congrArg Subtype.val he).symm.trans hz)

/-- The profinite product of countably many copies of the two-element group. -/
private abbrev ProductGroup := ℕ → C₂

private noncomputable abbrev trivialRep : TopRep ℤ ProductGroup :=
  TopRep.of (ContRepresentation.trivial ℤ ProductGroup (ZMod 2))

private theorem trivial_d_zero : (trivialRep.homogeneousCochains).d 0 1 = 0 := by
  apply ConcreteCategory.hom_ext
  intro f
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  rw [homogeneousCochains.d_apply]
  have hconst : f.val y = f.val x := by
    have h := f.property (x * y⁻¹)
    have hv := congrArg (fun w : C(ProductGroup, ZMod 2) ↦ w x) h
    change ((ContRepresentation.trivial ℤ ProductGroup (ZMod 2)).coind₁ (x * y⁻¹))
      f.val x = f.val x at hv
    simpa only [coind₁_apply_apply, trivial_apply, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      using hv
  change f.val y - f.val x = 0
  exact sub_eq_zero.mpr hconst

private def coord (i : ℕ) (g : ProductGroup) : ZMod 2 := (g i).toAdd

private theorem continuous_coord (i : ℕ) : Continuous (coord i) :=
  continuous_apply i

private theorem coord_mul (i : ℕ) (g h : ProductGroup) :
    coord i (g * h) = coord i g + coord i h := rfl

private def coordCochain (i : ℕ) : C(ProductGroup, C(ProductGroup, ZMod 2)) :=
  (⟨fun p ↦ coord i p.2 - coord i p.1,
    ((continuous_coord i).comp continuous_snd).sub
      ((continuous_coord i).comp continuous_fst)⟩ : C(ProductGroup × ProductGroup, ZMod 2)).curry

private noncomputable def coordInvariant (i : ℕ) : (trivialRep.homogeneousCochains).X 1 := by
  refine ⟨coordCochain i, ?_⟩
  intro g
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  change coord i (g⁻¹ * y) - coord i (g⁻¹ * x) = coord i y - coord i x
  rw [coord_mul, coord_mul]
  abel

private noncomputable def coordCycle (i : ℕ) :
    ((trivialRep.homogeneousCochains).d 1 2).hom.ker := by
  refine ⟨coordInvariant i, ?_⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  apply ContinuousMap.ext
  intro z
  change (coord i z - coord i y) -
    ((coord i z - coord i x) - (coord i y - coord i x)) = 0
  abel

private theorem coordCycle_injective : Function.Injective coordCycle := by
  classical
  intro i j hij
  by_contra h
  let g : ProductGroup := fun k ↦ Multiplicative.ofAdd (Pi.single (M := fun _ : ℕ ↦ ZMod 2) i 1 k)
  have heq := congrArg
    (fun f : ((trivialRep.homogeneousCochains).d 1 2).hom.ker ↦ f.val.val 1 g) hij
  change Pi.single (M := fun _ : ℕ ↦ ZMod 2) i 1 i - 0 = Pi.single (M := fun _ : ℕ ↦ ZMod 2) i 1 j - 0 at heq
  have hji : j ≠ i := fun e ↦ h e.symm
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hji, sub_zero, sub_zero] at heq
  have hz : (1 : ZMod 2) = 0 := heq
  exact one_ne_zero hz

private theorem two_kills_cycles
    (x : ((trivialRep.homogeneousCochains).d 1 2).hom.ker) : (2 : ℕ) • x = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  apply ContinuousMap.ext
  intro h
  change (2 : ℕ) • x.val.val g h = 0
  have kill (z : ZMod 2) : (2 : ℕ) • z = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact kill _

private theorem product_cohomology_not_fg : ¬ FinitelyGenerated (continuousCohomology 1 trivialRep) := by
  let C := trivialRep.homogeneousCochains
  let K := TopModuleCat.ker (C.d 1 2)
  let cyclesIso : C.cycles 1 ≅ K :=
    KernelFork.mapIsoOfIsLimit (C.cyclesIsKernel 1 2 (by simp))
      (TopModuleCat.isLimitKer _) (Iso.refl _)
  let e : continuousCohomology 1 trivialRep ≅ K :=
    (C.isoHomologyπ 0 1 (by simp) trivial_d_zero).symm ≪≫ cyclesIso
  let l := e.toContinuousLinearEquiv.toLinearEquiv.toAddEquiv
  intro hFG
  let : FinitelyGenerated (continuousCohomology 1 trivialRep) := hFG
  let : FinitelyGenerated K := AddGroup.fg_of_surjective (f := l.toAddMonoidHom) l.surjective
  let : Finite K := AddCommGroup.finite_of_fg_isAddTorsion _ fun x ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, two_kills_cycles x⟩
  let : Finite ℕ := Finite.of_injective (fun i ↦ (coordCycle i : K)) coordCycle_injective
  exact not_finite ℕ

private theorem not_preserves_fg :
    ¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated := by
  intro h
  have hcontinuous : Continuous (fun p : ProductGroup × trivialRep ↦
      trivialRep.ρ p.1 p.2) := continuous_snd
  exact product_cohomology_not_fg
    (h ProductGroup trivialRep hcontinuous AddGroup.fg_of_finite 1)

end OMA.S_mo_293326

open OMA.S_mo_293326 in
theorem OMA.solution : type_of% @OMA.S_mo_293326.main := by
  refine ⟨not_preserves_torsion_divisible, ?_, ?_, not_preserves_fg, ?_, ?_⟩
  · intro G _ _ _ _ _ _ M _ _ hM i
    exact torsion_embeds (cohomology_torsion M hM.1 i)
  · intro G _ _ _ _ _ _ M _ _ hM i
    exact subgroup_is_subquotient (torsion_embeds (cohomology_torsion M hM.1 i))
  · intro h
    apply not_preserves_fg
    intro G _ _ _ _ _ _ M _ hc hM i
    exact fg_of_subquotient (subgroup_is_subquotient (h G M hc hM i))
  · intro h
    apply not_preserves_fg
    intro G _ _ _ _ _ _ M _ hc hM i
    exact fg_of_subquotient (h G M hc hM i)
