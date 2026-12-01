import OMAStatements.S_mo_284138

open CategoryTheory CategoryTheory.Limits OMA.S_mo_284138

namespace OMA.P_mo_284138

universe u

private lemma exists_section_of_epi {X Y : ModuleCat.{u} ℝ} (p : X ⟶ Y) [Epi p] :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  let b := Module.Basis.ofVectorSpace ℝ Y
  have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp inferInstance
  choose pre hpre using fun i => hsurj (b i)
  let s : Y →ₗ[ℝ] X := b.constr ℝ pre
  refine ⟨ModuleCat.ofHom s, ?_⟩
  have hcomp : p.hom.comp s = LinearMap.id := b.ext fun i => by simp [s, hpre]
  ext y
  exact LinearMap.congr_fun hcomp y

private def isoToLinearEquiv {X Y : ModuleCat.{u} ℝ} (e : X ≅ Y) : X ≃ₗ[ℝ] Y :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by
      ext x
      have h := congrArg (fun f : Y ⟶ Y => f.hom x) e.inv_hom_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h ⊢
      exact h)
    (by
      ext x
      have h := congrArg (fun f : X ⟶ X => f.hom x) e.hom_inv_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h ⊢
      exact h)

private lemma finiteDimensional_and_finrank_le_of_homology
    (D : CochainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ)
    (hfin : FiniteDimensional ℝ (D.X i)) :
    FiniteDimensional ℝ (D.homology i) ∧
      Module.finrank ℝ (D.homology i) ≤ Module.finrank ℝ (D.X i) := by
  have hinj : Function.Injective (D.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
  have hsurj : Function.Surjective (D.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance
  have hfin_cyc : FiniteDimensional ℝ (D.cycles i) :=
    FiniteDimensional.of_injective (D.iCycles i).hom hinj
  have hfin_hom : FiniteDimensional ℝ (D.homology i) :=
    Module.Finite.of_surjective (D.homologyπ i).hom hsurj
  obtain ⟨t, ht⟩ := exists_section_of_epi (D.homologyπ i)
  have ht_inj : Function.Injective t.hom := by
    intro x y hxy
    have hx := congrArg (fun f : D.homology i ⟶ D.homology i => f.hom x) ht
    have hy := congrArg (fun f : D.homology i ⟶ D.homology i => f.hom y) ht
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  have hle1 : Module.finrank ℝ (D.cycles i) ≤ Module.finrank ℝ (D.X i) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hle2 : Module.finrank ℝ (D.homology i) ≤ Module.finrank ℝ (D.cycles i) :=
    LinearMap.finrank_le_finrank_of_injective ht_inj
  exact ⟨hfin_hom, hle2.trans hle1⟩

private lemma subsingleton_of_homology
    (D : CochainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ)
    (hsub : Subsingleton (D.X i)) :
    Subsingleton (D.homology i) := by
  have hinj : Function.Injective (D.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
  have hsurj : Function.Surjective (D.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance
  have hsub_cyc : Subsingleton (D.cycles i) := hinj.subsingleton
  exact hsurj.subsingleton

end OMA.P_mo_284138

open OMA.P_mo_284138 in
theorem OMA.solution : type_of% @OMA.S_mo_284138.main := by
  intro C D f hf degrees hfinD hsubD
  have hsec : ∀ i : ℤ,
      ∃ s : C.homology i ⟶ C.cycles i, s ≫ C.homologyπ i = 𝟙 (C.homology i) :=
    fun i => exists_section_of_epi (C.homologyπ i)
  choose s hs using hsec
  let g : representatives C ⟶ C :=
    { f := fun i => s i ≫ C.iCycles i
      comm' := fun i j _ => by
        ext x
        have hx := congrArg (fun φ : C.cycles i ⟶ C.X j => φ.hom ((s i).hom x)) (C.iCycles_d i j)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at hx
        show (C.d i j).hom ((C.iCycles i).hom ((s i).hom x)) =
          (C.iCycles j).hom ((s j).hom (0 : C.homology j))
        rw [hx, map_zero, map_zero] }
  have hg_mono : ∀ i : ℤ, Mono (g.f i) := by
    intro i
    have hs_mono : Mono (s i) := (ModuleCat.mono_iff_injective (s i)).mpr fun x y hxy => by
      have hx := congrArg (fun φ : C.homology i ⟶ C.homology i => φ.hom x) (hs i)
      have hy := congrArg (fun φ : C.homology i ⟶ C.homology i => φ.hom y) (hs i)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
    exact mono_comp (s i) (C.iCycles i)
  have hg_qiso : QuasiIso g := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hcyc_eq : HomologicalComplex.cyclesMap g i =
        (representatives C).iCycles i ≫ (s i : (representatives C).X i ⟶ C.cycles i) := by
      rw [← cancel_mono (C.iCycles i), HomologicalComplex.cyclesMap_i]
      ext x
      rfl
    have hnat : (representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i =
        (representatives C).iCycles i := by
      rw [HomologicalComplex.homologyπ_naturality, hcyc_eq]
      ext x
      have hx := congrArg (fun φ : C.homology i ⟶ C.homology i =>
        φ.hom ((representatives C).iCycles i x)) (hs i)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id] at hx ⊢
      exact hx
    have hiso_i : IsIso ((representatives C).iCycles i) :=
      (representatives C).isIso_iCycles i _ rfl rfl
    have : IsIso ((representatives C).homologyπ i) :=
      (representatives C).isIso_homologyπ _ i rfl rfl
    have : IsIso ((representatives C).homologyπ i ≫ HomologicalComplex.homologyMap g i) := by
      rw [hnat]; exact hiso_i
    exact IsIso.of_isIso_comp_left ((representatives C).homologyπ i)
      (HomologicalComplex.homologyMap g i)
  have hiso_f : ∀ i : ℤ, C.homology i ≅ D.homology i := fun i => by
    have : QuasiIsoAt f i := hf.quasiIsoAt i
    have : IsIso (HomologicalComplex.homologyMap f i) :=
      (quasiIsoAt_iff_isIso_homologyMap f i).mp inferInstance
    exact asIso (HomologicalComplex.homologyMap f i)
  refine ⟨g, hg_qiso, hg_mono, ?_, ?_⟩
  · intro i
    obtain ⟨hfin_Dh, hle_Dh⟩ := finiteDimensional_and_finrank_le_of_homology D i (hfinD i)
    let e : (C.homology i) ≃ₗ[ℝ] (D.homology i) := isoToLinearEquiv (hiso_f i)
    refine ⟨e.symm.finiteDimensional, ?_⟩
    change Module.finrank ℝ (C.homology i) ≤ Module.finrank ℝ (D.X i)
    rw [e.finrank_eq]
    exact hle_Dh
  · intro i hi
    have hsub_Dh : Subsingleton (D.homology i) := subsingleton_of_homology D i (hsubD i hi)
    let e : (C.homology i) ≃ₗ[ℝ] (D.homology i) := isoToLinearEquiv (hiso_f i)
    exact e.injective.subsingleton
