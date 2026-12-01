import OMAStatements.S_mo_27360

open CategoryTheory Limits

namespace OMA.P_mo_27360

open OMA.S_mo_27360

universe u

private lemma finite_cohomology {A : Type u} [CommRing A] [IsNoetherianRing A]
    {N : ModuleCat.{u} A} [Module.Finite A N] (I : InjectiveResolution N) :
    ∀ (n : ℕ) (M : ModuleCat.{u} A) [Module.Finite A M],
      Module.Finite A (cycles M I n ⧸ boundaries M I n) := by
  intro n
  induction n with
  | zero =>
    intro M _
    let ι0 : N ⟶ I.cocomplex.X 0 := I.ι.f 0
    have : Mono ι0 := (inferInstance : Mono (I.ι.f 0))
    let lift0 (f : cycles M I 0) : M ⟶ N :=
      I.isLimitKernelFork.lift (KernelFork.ofι f.1 (show f.1 ≫ I.cocomplex.d 0 1 = 0 from f.2))
    have hfac (f : cycles M I 0) : lift0 f ≫ ι0 = f.1 :=
      I.isLimitKernelFork.fac
        (KernelFork.ofι f.1 (show f.1 ≫ I.cocomplex.d 0 1 = 0 from f.2)) WalkingParallelPair.zero
    let toHomN : cycles M I 0 →ₗ[A] (M ⟶ N) :=
      { toFun := lift0
        map_add' := fun f g => (cancel_mono ι0).mp <| by
          rw [hfac (f + g), Preadditive.add_comp, hfac f, hfac g]
          rfl
        map_smul' := fun r f => (cancel_mono ι0).mp <| by
          rw [hfac (r • f), Linear.smul_comp, hfac f]
          rfl }
    have hinj : Function.Injective toHomN := by
      intro f g h
      ext1
      calc f.1 = toHomN f ≫ ι0 := (hfac f).symm
        _ = toHomN g ≫ ι0 := by rw [h]
        _ = g.1 := hfac g
    have : Module.Finite A (M ⟶ N) := Module.Finite.equiv ModuleCat.homLinearEquiv.symm
    have : IsNoetherian A (M ⟶ N) := isNoetherian_of_isNoetherianRing_of_finite A (M ⟶ N)
    have : Module.Finite A (cycles M I 0) := Module.Finite.of_injective toHomN hinj
    exact Module.Finite.quotient A (boundaries M I 0)
  | succ n ih =>
    intro M _
    obtain ⟨r, π, hπ_surj⟩ := Module.Finite.exists_fin' A M
    let eπ : ((Fin r → A) ⧸ LinearMap.ker π) ≃ₗ[A] M := π.quotKerEquivOfSurjective hπ_surj
    let F : ModuleCat.{u} A := ModuleCat.of A (Fin r → A)
    let π' : F ⟶ M := ModuleCat.ofHom π
    let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker π)
    let ι : K ⟶ F := ModuleCat.ofHom (LinearMap.ker π).subtype
    have : Module.Finite A F := inferInstance
    have : IsNoetherian A F := isNoetherian_of_isNoetherianRing_of_finite A F
    have : Module.Finite A K :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker π))
    have hιπ : ι ≫ π' = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact x.2
    have hι_inj : Function.Injective ι := Subtype.coe_injective
    have : Mono ι := (ModuleCat.mono_iff_injective ι).mpr hι_inj
    let liftM {Y : ModuleCat.{u} A} (f : F ⟶ Y) (hker : LinearMap.ker π ≤ LinearMap.ker f.hom) :
        M ⟶ Y :=
      ModuleCat.ofHom (((LinearMap.ker π).liftQ f.hom hker).comp eπ.symm.toLinearMap)
    have liftM_fac {Y : ModuleCat.{u} A} (f : F ⟶ Y)
        (hker : LinearMap.ker π ≤ LinearMap.ker f.hom) : π' ≫ liftM f hker = f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((LinearMap.ker π).liftQ f.hom hker) (eπ.symm (π x)) = f x
      have hx : eπ (Submodule.Quotient.mk x) = π x := rfl
      rw [← hx, eπ.symm_apply_apply, Submodule.liftQ_apply]
    let d_n := I.cocomplex.d n (n + 1)
    let d_n1 := I.cocomplex.d (n + 1) (n + 2)
    let W : Submodule A (F ⟶ I.cocomplex.X n) :=
      LinearMap.ker
        ((Linear.leftComp A (I.cocomplex.X (n + 1)) ι).comp (Linear.rightComp A F d_n))
    let α : W →ₗ[A] (cycles K I n ⧸ boundaries K I n) :=
      { toFun := fun g =>
          Submodule.Quotient.mk ⟨ι ≫ g.1, by
            change (ι ≫ g.1) ≫ d_n = 0
            rw [Category.assoc]
            exact g.2⟩
        map_add' := fun g₁ g₂ => rfl
        map_smul' := fun c g => rfl }
    have hker_of_W : ∀ (g : W), LinearMap.ker π ≤ LinearMap.ker (g.1 ≫ d_n).hom := by
      intro g x hx
      have hg := ModuleCat.hom_ext_iff.mp g.2
      exact congrArg (fun f => f ⟨x, hx⟩) hg
    let z_of (g : W) : M ⟶ I.cocomplex.X (n + 1) := liftM (g.1 ≫ d_n) (hker_of_W g)
    have hz_fac (g : W) : π' ≫ z_of g = g.1 ≫ d_n := liftM_fac _ _
    have hz_add (g₁ g₂ : W) : z_of (g₁ + g₂) = z_of g₁ + z_of g₂ := by
      apply ModuleCat.hom_ext
      ext x
      obtain ⟨y, rfl⟩ := hπ_surj x
      have h1 : (π' ≫ z_of (g₁ + g₂)) y = ((g₁.1 + g₂.1) ≫ d_n) y :=
        congrArg (fun f => f y) (ModuleCat.hom_ext_iff.mp (hz_fac (g₁ + g₂)))
      have h2 : (π' ≫ z_of g₁) y = (g₁.1 ≫ d_n) y :=
        congrArg (fun f => f y) (ModuleCat.hom_ext_iff.mp (hz_fac g₁))
      have h3 : (π' ≫ z_of g₂) y = (g₂.1 ≫ d_n) y :=
        congrArg (fun f => f y) (ModuleCat.hom_ext_iff.mp (hz_fac g₂))
      change (π' ≫ z_of (g₁ + g₂)) y = (π' ≫ z_of g₁) y + (π' ≫ z_of g₂) y
      rw [h1, h2, h3, Preadditive.add_comp]
      rfl
    have hz_smul (c : A) (g : W) : z_of (c • g) = c • z_of g := by
      apply ModuleCat.hom_ext
      ext x
      obtain ⟨y, rfl⟩ := hπ_surj x
      have h1 : (π' ≫ z_of (c • g)) y = ((c • g.1) ≫ d_n) y :=
        congrArg (fun f => f y) (ModuleCat.hom_ext_iff.mp (hz_fac (c • g)))
      have h2 : (π' ≫ z_of g) y = (g.1 ≫ d_n) y :=
        congrArg (fun f => f y) (ModuleCat.hom_ext_iff.mp (hz_fac g))
      change (π' ≫ z_of (c • g)) y = c • (π' ≫ z_of g) y
      rw [h1, h2, Linear.smul_comp]
      rfl
    have hz_cyc (g : W) : z_of g ∈ cycles M I (n + 1) := by
      change z_of g ≫ d_n1 = 0
      apply ModuleCat.hom_ext
      ext x
      obtain ⟨y, rfl⟩ := hπ_surj x
      have hdd : d_n ≫ d_n1 = 0 := I.cocomplex.d_comp_d n (n + 1) (n + 2)
      have hcomp : (π' ≫ z_of g) ≫ d_n1 = 0 := by
        rw [hz_fac g, Category.assoc, hdd, Limits.comp_zero]
      change ((π' ≫ z_of g) ≫ d_n1) y = 0
      rw [hcomp]
      rfl
    let β : W →ₗ[A] (cycles M I (n + 1) ⧸ boundaries M I (n + 1)) :=
      { toFun := fun g => Submodule.Quotient.mk ⟨z_of g, hz_cyc g⟩
        map_add' := fun g₁ g₂ => by
          apply congrArg Submodule.Quotient.mk
          ext1
          exact hz_add g₁ g₂
        map_smul' := fun c g => by
          apply congrArg Submodule.Quotient.mk
          ext1
          exact hz_smul c g }
    have hβ_surj : Function.Surjective β := by
      intro q
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective (boundaries M I (n + 1)) q
      have hex : ∀ i : Fin r, ∃ y : I.cocomplex.X n, d_n y = (π' ≫ z) (Pi.single i 1) := by
        intro i
        have hzero : d_n1 ((π' ≫ z) (Pi.single i 1)) = 0 := by
          have hz0 : z ≫ d_n1 = 0 := hz
          have hcomp : (π' ≫ z) ≫ d_n1 = 0 := by rw [Category.assoc, hz0, Limits.comp_zero]
          exact congrArg (fun f => f (Pi.single i 1)) (ModuleCat.hom_ext_iff.mp hcomp)
        exact (ShortComplex.moduleCat_exact_iff _).mp (I.exact_succ n) _ hzero
      choose y hy using hex
      let g_hom : (Fin r → A) →ₗ[A] I.cocomplex.X n := (Pi.basisFun A (Fin r)).constr A y
      let g : F ⟶ I.cocomplex.X n := ModuleCat.ofHom g_hom
      have hgd : g ≫ d_n = π' ≫ z := by
        apply ModuleCat.hom_ext
        apply (Pi.basisFun A (Fin r)).ext
        intro i
        change d_n (g_hom ((Pi.basisFun A (Fin r)) i)) = (π' ≫ z) ((Pi.basisFun A (Fin r)) i)
        rw [(Pi.basisFun A (Fin r)).constr_basis A y i, Pi.basisFun_apply, hy i]
      have hgW : g ∈ W := by
        change ι ≫ g ≫ d_n = 0
        rw [hgd, ← Category.assoc, hιπ, Limits.zero_comp]
      refine ⟨⟨g, hgW⟩, ?_⟩
      apply congrArg Submodule.Quotient.mk
      ext1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := hπ_surj x
      change (π' ≫ z_of ⟨g, hgW⟩) v = (π' ≫ z) v
      rw [hz_fac ⟨g, hgW⟩, hgd]
    have hker_le : LinearMap.ker α ≤ LinearMap.ker β := by
      intro g hg
      rw [LinearMap.mem_ker] at hg ⊢
      change Submodule.Quotient.mk _ = 0 at hg
      rw [Submodule.Quotient.mk_eq_zero] at hg
      obtain ⟨h₀, hh₀⟩ := hg
      have : Injective (I.cocomplex.X (n - 1)) := I.injective (n - 1)
      let h : F ⟶ I.cocomplex.X (n - 1) := Injective.factorThru h₀ ι
      have hh : ι ≫ h = h₀ := Injective.comp_factorThru h₀ ι
      let diff_prev := I.cocomplex.d (n - 1) n
      have hh₀' : h₀ ≫ diff_prev = ι ≫ g.1 := hh₀
      let g' : F ⟶ I.cocomplex.X n := g.1 - h ≫ diff_prev
      have hg'_ker : LinearMap.ker π ≤ LinearMap.ker g'.hom := by
        intro x hx
        have hιg' : ι ≫ g' = 0 := by
          calc ι ≫ g' = ι ≫ g.1 - (ι ≫ h) ≫ diff_prev := by simp [g', Category.assoc]
            _ = ι ≫ g.1 - h₀ ≫ diff_prev := by rw [hh]
            _ = ι ≫ g.1 - ι ≫ g.1 := by rw [hh₀']
            _ = 0 := sub_self _
        exact congrArg (fun f => f ⟨x, hx⟩) (ModuleCat.hom_ext_iff.mp hιg')
      let u : M ⟶ I.cocomplex.X n := liftM g' hg'_ker
      have hu_fac : π' ≫ u = g' := liftM_fac _ _
      have hdd_prev : diff_prev ≫ d_n = 0 := by
        cases n with
        | zero =>
          have hs : diff_prev = 0 := I.cocomplex.shape 0 0 (by simp)
          rw [hs, Limits.zero_comp]
        | succ m =>
          exact I.cocomplex.d_comp_d m (m + 1) (m + 2)
      have hud : differential M I ((n + 1) - 1) (n + 1) u = z_of g := by
        change u ≫ d_n = z_of g
        apply ModuleCat.hom_ext
        ext x
        obtain ⟨v, rfl⟩ := hπ_surj x
        change (π' ≫ u ≫ d_n) v = (π' ≫ z_of g) v
        rw [← Category.assoc, hu_fac, hz_fac g]
        simp [g', Preadditive.sub_comp, Category.assoc, hdd_prev]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨u, by simpa using hud⟩
    have : Module.Finite A (cycles K I n ⧸ boundaries K I n) := ih K
    have : IsNoetherian A (cycles K I n ⧸ boundaries K I n) :=
      isNoetherian_of_isNoetherianRing_of_finite A (cycles K I n ⧸ boundaries K I n)
    have : Module.Finite A (W ⧸ LinearMap.ker α) :=
      Module.Finite.of_injective
        ((Submodule.subtype α.range).comp α.quotKerEquivRange.toLinearMap)
        (Subtype.coe_injective.comp α.quotKerEquivRange.injective)
    let q := Submodule.liftQ (LinearMap.ker α) β hker_le
    have hq_surj : Function.Surjective q := by
      intro y
      obtain ⟨w, hw⟩ := hβ_surj y
      exact ⟨Submodule.Quotient.mk w, hw⟩
    exact Module.Finite.of_surjective q hq_surj

theorem main_proof : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N]
    (I : InjectiveResolution N) (n : ℕ),
    Module.Finite A (cycles M I n ⧸ boundaries M I n) := by
  intro A _ _ M N _ _ I n
  exact finite_cohomology I n M

end OMA.P_mo_27360

theorem OMA.solution : type_of% @OMA.S_mo_27360.main :=
  OMA.P_mo_27360.main_proof
