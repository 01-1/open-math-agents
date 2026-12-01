import OMAStatements.S_mo_289167
import Mathlib
open CategoryTheory Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289167.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ (by
    intro U hU
    exact ⟨⊥, by simp [nhds_discrete], by simpa using mem_of_mem_nhds hU⟩)
  letI : TopologicalSpace (ULift ℝ) := ⊥
  letI : DiscreteTopology (ULift ℝ) := ⟨rfl⟩
  let D : TopModuleCat ℤ := TopModuleCat.of ℤ (ULift ℝ)
  let E : TopModuleCat ℤ := TopModuleCat.of ℤ ℝ
  let f : D ⟶ E := TopModuleCat.ofHom
    { toLinearMap :=
        { toFun := ULift.down
          map_add' := by intro x y; rfl
          map_smul' := by intro a x; rfl }
      cont := continuous_of_discreteTopology }
  haveI : Mono f := ConcreteCategory.mono_of_injective f (by
    intro x y hxy
    exact ULift.ext x y hxy)
  haveI : Epi f := ConcreteCategory.epi_of_surjective f (by
    intro x
    exact ⟨ULift.up x, rfl⟩)
  haveI : IsIso (e.inverse.map f) := isIso_of_mono_of_epi _
  haveI : IsIso f := isIso_of_reflects_iso f e.inverse
  have hc := (ConcreteCategory.hom (inv f)).continuous
  have he (x : ℝ) : (ConcreteCategory.hom (inv f)) x = ULift.up x := by
    apply ULift.ext
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id f) x
  have hh := (isOpen_discrete ({ULift.up (0 : ℝ)} : Set (ULift ℝ))).preimage hc
  change IsOpen ((fun x : ℝ => (ConcreteCategory.hom (inv f)) x) ⁻¹' {ULift.up 0}) at hh
  have hs : ((fun x : ℝ => (ConcreteCategory.hom (inv f)) x) ⁻¹' {ULift.up 0}) = ({0} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      have hx' := congrArg ULift.down hx
      simpa [he] using hx'
    · intro hx
      have : x = 0 := by simpa using hx
      subst x
      exact he 0
  rw [hs] at hh
  exact (not_isOpen_singleton (0 : ℝ)) hh
